use ltc::parser::parse_program;
use ltc::{
    decode_raw, encode_raw, eval_term, eval_term_with_config, CatalanTable, Loader, RawTerm,
    RuleId, RunConfig, Vm, VmError,
};
use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

fn native_trees_of_nu(nu: usize) -> Vec<RawTerm> {
    if nu == 1 {
        return vec![RawTerm::Delta];
    }
    let mut out = Vec::new();
    for t in native_trees_of_nu(nu - 1) {
        out.push(RawTerm::stem(t));
    }
    for left_nu in 1..=(nu - 2) {
        let right_nu = nu - 1 - left_nu;
        let ls = native_trees_of_nu(left_nu);
        let rs = native_trees_of_nu(right_nu);
        for l in &ls {
            for r in &rs {
                out.push(RawTerm::fork(l.clone(), r.clone()));
            }
        }
    }
    out
}

#[test]
fn verify_strictly_minimal_syntax_no_builtins_no_lambdas() {
    // No lambdas
    assert!(parse_program("def f = \\x -> x").is_err());
    // No let expressions
    assert!(parse_program("def f = let x = Δ in x").is_err());
    // No parameterized defs
    assert!(parse_program("def f x = x").is_err());
    // No built-in L / S / F / Delay / Copy without imports
    let mut loader = Loader::new();
    for name in ["L", "S", "F", "I", "B", "C", "Copy", "Delay", "Delta"] {
        assert!(
            loader.compile_source(&format!("def x = {}\n", name), None).is_err(),
            "`{}` must not be a built-in",
            name
        );
    }

    // `def` stays strictly literal (unreduced); `norm def` reduces at load time
    let env = loader
        .compile_source(
            "from std/tags import I\ndef lit = I Δ\nnorm def reduced = I Δ\n",
            None,
        )
        .unwrap();
    let lit = env.defs.get("lit").unwrap();
    let reduced = env.defs.get("reduced").unwrap();
    assert!(!lit.is_native());
    assert_eq!(lit.record_count(), 7); // ((Δ Δ) Δ) Δ
    assert_eq!(*reduced, RawTerm::Delta);
}

#[test]
fn verify_exact_erase_and_copy_contracts() {
    let mut loader = Loader::new();
    let tags = loader.load_module("std/tags", None).unwrap();
    let erase_l = RawTerm::app(tags.defs["Erase"].clone(), RawTerm::Delta);
    let copy_op = tags.defs["Copy"].clone();

    let mut vm = Vm::new();
    let cfg = RunConfig {
        max_steps: None,
        track_histogram: true,
    };

    let mut checked = 0;
    for nu in 1..=5 {
        for v in native_trees_of_nu(nu) {
            let (v_nu, v_leaves) = v.native_metrics().unwrap();

            // Erase L v ->^(nu) L
            let (out, stats) = vm
                .eval(&RawTerm::app(erase_l.clone(), v.clone()), &cfg)
                .unwrap();
            assert_eq!(out, RawTerm::Delta);
            assert_eq!(stats.steps as usize, v_nu);

            // Copy v ->^(2*nu - leaves) F(v, v)
            let (out, stats) = vm
                .eval(&RawTerm::app(copy_op.clone(), v.clone()), &cfg)
                .unwrap();
            assert_eq!(out, RawTerm::fork(v.clone(), v.clone()));
            assert_eq!(stats.steps as usize, 2 * v_nu - v_leaves);

            checked += 1;
        }
    }
    assert_eq!(checked, 17);
}

#[test]
fn verify_native_currying_capture_and_static_edge_cases() {
    // Capture with static `f = L`: F(F(L, L), g) x -> L (F(g, x)) = S(F(g, x)) in 1 Capture step!
    let g = RawTerm::stem(RawTerm::Delta);
    let x = RawTerm::fork(RawTerm::Delta, RawTerm::Delta);
    let cap_l = RawTerm::app(
        RawTerm::fork(RawTerm::fork(RawTerm::Delta, RawTerm::Delta), g.clone()),
        x.clone(),
    );
    let cfg = RunConfig {
        max_steps: None,
        track_histogram: true,
    };
    let (out, stats) = eval_term_with_config(&cap_l, &cfg).unwrap();
    assert_eq!(out, RawTerm::stem(RawTerm::fork(g, x)));
    assert_eq!(stats.steps, 1);
    assert_eq!(stats.histogram.unwrap()[RuleId::Capture as usize], 1);
    assert_eq!(stats.intrinsic_edit_cost(), Some(8));

    // Repeat with static `p = L`: F(F(F(L, S(L)), L), L) x
    // Must match Repeat (NOT Repeat.Handoff, which needs payload S(x))!
    let mut loader = Loader::new();
    let env = loader
        .compile_source("from std/tags import Repeat\neval Repeat Δ Δ\n", None)
        .unwrap();
    let (out, stats) = eval_term_with_config(&env.evals[0], &cfg).unwrap();
    // Copy L -> F(L, L); Handoff(L)(F(L, L)) -> Unapply(S(P(L))) (L L) = Unapply(S(P(L))) S(L) -> S(P(L)) L = F(P(L), L)
    assert!(out.is_native());
    assert_eq!(stats.histogram.unwrap()[RuleId::Repeat as usize], 1);
    assert_eq!(stats.histogram.unwrap()[RuleId::Repeat_Handoff as usize], 1);
}

#[test]
fn verify_fallback_canonical_transition() {
    let non_tag = RawTerm::fork(
        RawTerm::fork(RawTerm::Delta, RawTerm::Delta),
        RawTerm::fork(RawTerm::Delta, RawTerm::Delta),
    );
    let p = RawTerm::stem(RawTerm::Delta);
    let z = RawTerm::fork(RawTerm::Delta, RawTerm::Delta);
    let term = RawTerm::app(RawTerm::fork(non_tag.clone(), p.clone()), z.clone());

    let cfg = RunConfig {
        max_steps: None,
        track_histogram: true,
    };
    let (out, stats) = eval_term_with_config(&term, &cfg).unwrap();
    assert_eq!(out, RawTerm::fork(non_tag, RawTerm::fork(p, z)));
    assert_eq!(stats.steps, 1);
    assert_eq!(stats.histogram.unwrap()[RuleId::Fallback as usize], 1);
    assert_eq!(stats.intrinsic_edit_cost(), Some(4));
    assert_eq!(stats.two_block_edit_cost(), Some(4));
    assert_eq!(stats.physical_alloc_records(), Some(6));
    assert_eq!(stats.physical_reclaim_records(), Some(4));

    // Closed tag outside its domain: Pop (F(S(L), L)) with payload L applied to L (expects S(x))
    let mut loader = Loader::new();
    let env = loader
        .compile_source("from std/tags import Pop, tag_Pop\neval Pop Δ\n", None)
        .unwrap();
    let (out2, stats2) = eval_term_with_config(&env.evals[0], &cfg).unwrap();
    let expected = RawTerm::fork(
        env.defs["tag_Pop"].clone(),
        RawTerm::fork(RawTerm::Delta, RawTerm::Delta),
    );
    assert_eq!(out2, expected);
    assert_eq!(stats2.steps, 1);
    assert_eq!(stats2.histogram.unwrap()[RuleId::Fallback as usize], 1);
}

#[test]
fn verify_all_point_free_stdlib_modules() {
    let mut loader = Loader::new();
    let src = r#"
from std/prelude import *

# Booleans
eval not true
eval not false
eval and true false
eval and true true
eval or false true
eval or false false
eval xor true true
eval xor true false
eval if_env n5 succ pred true
eval if_env n5 succ pred false

# Pairs & structural primitives
eval fst (pair n3 n7)
eval snd (pair n3 n7)
eval fst (swap (pair n3 n7))
eval fst (bimap succ pred (pair n3 n7))
eval snd (bimap succ pred (pair n3 n7))
eval Pop (S n4)
eval UnitLeft (F L n6)
eval UnitRight (F n6 L)
eval fst (Interchange (F (F n1 n2) (F n3 n4)))
eval Rebuild (Inspect (F n2 n3))
eval fst (ObserveRoot (S n4))
eval Partial add n3 n4
eval force (Delay (add n3) n4)

# Nats & tree_size
eval is_zero n0
eval is_zero n2
eval pred n5
eval add n4 n6
eval sub n9 n4
eval sub n2 n7
eval mul n4 n5
eval le n3 n5
eval le n5 n3
eval lt n3 n3
eval lt n3 n4
eval eq n5 (add n2 n3)
eval eq n5 n6
eval tree_size (F (S L) (F L (S (S L))))

# Lists
def xs = cons n1 (cons n2 (cons n3 nil))
eval is_nil nil
eval is_nil xs
eval head xs
eval length xs
eval length (append xs xs)
eval head (reverse xs)
eval head (map_list (add n10) xs)
eval foldl add n0 xs
eval foldl add n0 (map_list (mul n2) xs)
"#;
    let env = loader.compile_source(src, None).unwrap();
    let mut vm = Vm::new();
    let cfg = RunConfig::default();
    let outs: Vec<RawTerm> = env
        .evals
        .iter()
        .map(|e| vm.eval(e, &cfg).unwrap().0)
        .collect();

    assert_eq!(outs[0].as_bool(), Some(false));
    assert_eq!(outs[1].as_bool(), Some(true));
    assert_eq!(outs[2].as_bool(), Some(false));
    assert_eq!(outs[3].as_bool(), Some(true));
    assert_eq!(outs[4].as_bool(), Some(true));
    assert_eq!(outs[5].as_bool(), Some(false));
    assert_eq!(outs[6].as_bool(), Some(false));
    assert_eq!(outs[7].as_bool(), Some(true));
    assert_eq!(outs[8].as_nat(), Some(6));
    assert_eq!(outs[9].as_nat(), Some(4));

    assert_eq!(outs[10].as_nat(), Some(3));
    assert_eq!(outs[11].as_nat(), Some(7));
    assert_eq!(outs[12].as_nat(), Some(7));
    assert_eq!(outs[13].as_nat(), Some(4));
    assert_eq!(outs[14].as_nat(), Some(6));
    assert_eq!(outs[15].as_nat(), Some(4));
    assert_eq!(outs[16].as_nat(), Some(6));
    assert_eq!(outs[17].as_nat(), Some(6));
    assert_eq!(outs[18], RawTerm::fork(RawTerm::from_nat(1), RawTerm::from_nat(3)));
    assert_eq!(outs[19], RawTerm::fork(RawTerm::from_nat(2), RawTerm::from_nat(3)));
    assert_eq!(outs[20].as_nat(), Some(1)); // S(L) stem root code
    assert_eq!(outs[21].as_nat(), Some(7));
    assert_eq!(outs[22].as_nat(), Some(7));

    assert_eq!(outs[23].as_bool(), Some(true));
    assert_eq!(outs[24].as_bool(), Some(false));
    assert_eq!(outs[25].as_nat(), Some(4));
    assert_eq!(outs[26].as_nat(), Some(10));
    assert_eq!(outs[27].as_nat(), Some(5));
    assert_eq!(outs[28].as_nat(), Some(0));
    assert_eq!(outs[29].as_nat(), Some(20));
    assert_eq!(outs[30].as_bool(), Some(true));
    assert_eq!(outs[31].as_bool(), Some(false));
    assert_eq!(outs[32].as_bool(), Some(false));
    assert_eq!(outs[33].as_bool(), Some(true));
    assert_eq!(outs[34].as_bool(), Some(true));
    assert_eq!(outs[35].as_bool(), Some(false));
    assert_eq!(outs[36].as_nat(), Some(8));

    assert_eq!(outs[37].as_bool(), Some(true));
    assert_eq!(outs[38].as_bool(), Some(false));
    assert_eq!(outs[39].as_nat(), Some(1));
    assert_eq!(outs[40].as_nat(), Some(3));
    assert_eq!(outs[41].as_nat(), Some(6));
    assert_eq!(outs[42].as_nat(), Some(3));
    assert_eq!(outs[43].as_nat(), Some(11));
    assert_eq!(outs[44].as_nat(), Some(6));
    assert_eq!(outs[45].as_nat(), Some(12));
}

#[test]
fn verify_imports_binary_catalan_import_and_cycle_detection() {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("ltc129_test_{}", nonce));
    fs::create_dir_all(&dir).unwrap();

    let mod_a = dir.join("helpers.ltc");
    fs::write(
        &mod_a,
        "from std/tags import B, Copy, Unapply\nfrom std/nat import add, mul\nnorm def double = B (Unapply add) Copy\nnorm def square = B (Unapply mul) Copy\n",
    )
    .unwrap();

    let mut loader = Loader::new();
    let loaded_a = loader.load_file(&mod_a).unwrap();
    let double_tree = loaded_a.defs.get("double").unwrap();
    let bin_path = dir.join("double.bin");
    let encoded = encode_raw(double_tree);
    fs::write(&bin_path, &encoded).unwrap();
    assert_eq!(decode_raw(&encoded), *double_tree);

    let main_file = dir.join("main.ltc");
    fs::write(
        &main_file,
        r#"
import "./helpers" as H
from std/nat import n4
import bin "double.bin" as double_bin

eval H.square n4
eval double_bin (H.double n4)
"#,
    )
    .unwrap();

    let loaded_main = loader.load_file(&main_file).unwrap();
    let (r1, _) = eval_term(&loaded_main.evals[0]).unwrap();
    let (r2, _) = eval_term(&loaded_main.evals[1]).unwrap();
    assert_eq!(r1.as_nat(), Some(16));
    assert_eq!(r2.as_nat(), Some(16));

    // Cycle detection
    let cyc1 = dir.join("cyc1.ltc");
    let cyc2 = dir.join("cyc2.ltc");
    fs::write(&cyc1, "import \"./cyc2\"\ndef a = Δ\n").unwrap();
    fs::write(&cyc2, "import \"./cyc1\"\ndef b = Δ\n").unwrap();
    let err = loader.load_file(&cyc1).unwrap_err();
    assert!(err.contains("circular import"), "unexpected error: {}", err);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn verify_step_limit_on_divergent_repeat_loop() {
    let mut loader = Loader::new();
    let env = loader
        .compile_source("from std/prelude import *\ndef spin = Repeat cont Δ\n", None)
        .unwrap();
    let spin = env.defs.get("spin").unwrap();
    let mut vm = Vm::new();
    let err = vm
        .eval(
            spin,
            &RunConfig {
                max_steps: Some(500),
                track_histogram: false,
            },
        )
        .unwrap_err();
    assert_eq!(err, VmError::StepLimitExceeded(500));

    // VM remains clean and leak-free after step-limit abort
    let (ok, stats) = vm.eval(&RawTerm::Delta, &RunConfig::default()).unwrap();
    assert_eq!(ok, RawTerm::Delta);
    assert_eq!(stats.steps, 0);
    assert_eq!(vm.live_dynamic_nodes(), 0);
}

#[test]
fn verify_catalan_bijection_on_real_programs() {
    let mut loader = Loader::new();
    let env = loader
        .compile_source(
            "from std/nat import add, mul, n3, n4\ndef expr = mul (add n3 n4) n3\n",
            None,
        )
        .unwrap();
    let expr = env.defs.get("expr").unwrap();
    let mut table = CatalanTable::new();
    let bytes = table.encode(expr);
    let decoded = table.decode(&bytes);
    assert_eq!(&decoded, expr);

    let (out, _) = eval_term(&decoded).unwrap();
    assert_eq!(out.as_nat(), Some(21));
}
