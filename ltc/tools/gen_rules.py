#!/usr/bin/env python3
"""Generate ltc/src/rules_gen.rs and ltc/std/tags.ltc from tree_calculus_edit_rules_129.json.

Reads tree_calculus_edit_rules_129.json directly from
Research/tree_calculus_intrinsic_edit_research.zip, verifies its exact SHA-256
digest, and emits:
  1. ltc/src/rules_gen.rs:
     - Subtree-closed static constant nodes
     - O(1) bottom-up automaton tables STEM_STATE and FORK_STATE
     - All 49 RuleId variants (48 successful + Fallback) with exact intrinsic
       ordered-forest edit costs, two-block upper bounds, and physical record
       allocation/reclamation budgets
     - Fully compiled, zero-recursion, tail-call-optimized `dispatch_apply`
       handling both the closed tags and the 2 generic-head rules
       (`Capture` and `Repeat`).
  2. ltc/std/tags.ltc:
     - Pure point-free definitions written ONLY with Δ, application, and `def`
       (zero built-ins, zero lambdas).
"""
from __future__ import annotations

import hashlib
import json
import zipfile
from collections import defaultdict
from pathlib import Path

EXPECTED_SHA256 = "ae63fbb2feac4d5bebcf5070489377462374028598a811c52e08f7f7413fae49"


def raw_to_native(t):
    """Convert raw ['D'] / ['A', l, r] / ['V', name] into native AST:
    ('L',), ('S', x), ('F', x, y), ('V', name), or ('App', l, r).
    """
    if t == ["D"]:
        return ("L",)
    if t[0] == "V":
        return ("V", t[1])
    assert t[0] == "A", t
    l, r = t[1], t[2]
    if l == ["D"]:
        return ("S", raw_to_native(r))
    if l[0] == "A" and l[1] == ["D"]:
        return ("F", raw_to_native(l[2]), raw_to_native(r))
    return ("App", raw_to_native(l), raw_to_native(r))


def spec_tag_to_native(t):
    """Convert raw tag tree ['D'] / ['A', ...] or native ['L']/['S']/['F'] into native tuple."""
    if t == ["D"] or t == ["L"]:
        return ("L",)
    if t[0] == "S":
        return ("S", spec_tag_to_native(t[1]))
    if t[0] == "F":
        return ("F", spec_tag_to_native(t[1]), spec_tag_to_native(t[2]))
    if t[0] == "A":
        return raw_to_native(t)
    raise ValueError(f"Unknown tag node: {t}")


def count_raw_literals(t) -> int:
    if t == ["D"]:
        return 1
    if t[0] == "V":
        return 0
    assert t[0] == "A", t
    return 1 + count_raw_literals(t[1]) + count_raw_literals(t[2])


def native_size(n) -> int:
    if n[0] == "L":
        return 1
    if n[0] == "S":
        return 1 + native_size(n[1])
    if n[0] == "F":
        return 1 + native_size(n[1]) + native_size(n[2])
    raise ValueError(n)


def is_const_native(n) -> bool:
    if n[0] == "L":
        return True
    if n[0] == "S":
        return is_const_native(n[1])
    if n[0] == "F":
        return is_const_native(n[1]) and is_const_native(n[2])
    return False


def collect_const_subtrees(n, out: set):
    if is_const_native(n):
        out.add(n)
    if n[0] == "S":
        collect_const_subtrees(n[1], out)
    elif n[0] == "F":
        collect_const_subtrees(n[1], out)
        collect_const_subtrees(n[2], out)
    elif n[0] == "App":
        collect_const_subtrees(n[1], out)
        collect_const_subtrees(n[2], out)


def is_pure_rhs(n) -> bool:
    if n[0] in ("L", "V"):
        return True
    if n[0] == "S":
        return is_pure_rhs(n[1])
    if n[0] == "F":
        return is_pure_rhs(n[1]) and is_pure_rhs(n[2])
    return False


def native_to_lsf(n) -> str:
    if n[0] == "L":
        return "L"
    if n[0] == "S":
        return f"S({native_to_lsf(n[1])})"
    if n[0] == "F":
        return f"F({native_to_lsf(n[1])}, {native_to_lsf(n[2])})"
    raise ValueError(n)


def native_to_delta(n, paren: bool = False) -> str:
    """Format a closed native tree strictly using Δ and left-associative application."""
    if n[0] == "L":
        return "Δ"
    if n[0] == "S":
        inner = f"Δ {native_to_delta(n[1], paren=True)}"
        return f"({inner})" if paren else inner
    if n[0] == "F":
        inner = f"Δ {native_to_delta(n[1], paren=True)} {native_to_delta(n[2], paren=True)}"
        return f"({inner})" if paren else inner
    raise ValueError(n)


def rust_ident_rule(name: str) -> str:
    return name.replace(".", "_")


def rust_var(v: str) -> str:
    return f"v_{v}"


def main():
    repo_root = Path(__file__).resolve().parents[2]
    zip_path = repo_root / "Research" / "tree_calculus_intrinsic_edit_research.zip"
    with zipfile.ZipFile(zip_path) as z:
        raw_bytes = z.read("tree_calculus_edit_rules_129.json")

    digest = hashlib.sha256(raw_bytes).hexdigest()
    assert digest == EXPECTED_SHA256, f"SHA-256 mismatch: {digest} != {EXPECTED_SHA256}"
    data = json.loads(raw_bytes)

    succ_rules = [r for r in data["rules"] if not r.get("fallback")]
    fb_rules = [r for r in data["rules"] if r.get("fallback")]
    assert len(succ_rules) == 48 and len(fb_rules) == 81

    # Collect all closed native subtrees across all LHS & RHS of successful rules
    const_subtrees: set[tuple] = set()
    for r in succ_rules:
        lhs = r["lhs"]
        assert lhs[0] == "A" and lhs[1][0] == "A" and lhs[1][1][0] == "A" and lhs[1][1][1] == ["D"]
        collect_const_subtrees(raw_to_native(lhs[1][1][2]), const_subtrees)
        collect_const_subtrees(raw_to_native(lhs[1][2]), const_subtrees)
        collect_const_subtrees(raw_to_native(lhs[2]), const_subtrees)
        collect_const_subtrees(raw_to_native(r["rhs"]), const_subtrees)

    # Verify subtree closure
    for t in list(const_subtrees):
        if t[0] == "S":
            assert t[1] in const_subtrees
        elif t[0] == "F":
            assert t[1] in const_subtrees and t[2] in const_subtrees

    ordered_consts = sorted(const_subtrees, key=lambda t: (native_size(t), native_to_lsf(t)))
    assert ordered_consts[0] == ("L",)
    const_to_id = {t: i + 1 for i, t in enumerate(ordered_consts)}
    num_static = len(ordered_consts)
    first_dynamic = num_static + 1

    parsed_rules = []
    for idx, r in enumerate(succ_rules):
        lhs = r["lhs"]
        a_pat = raw_to_native(lhs[1][1][2])
        p_pat = raw_to_native(lhs[1][2])
        z_pat = raw_to_native(lhs[2])
        rhs = raw_to_native(r["rhs"])
        parsed_rules.append({
            "idx": idx,
            "name": r["name"],
            "ident": rust_ident_rule(r["name"]),
            "a_pat": a_pat,
            "a_const_id": const_to_id[a_pat] if is_const_native(a_pat) else None,
            "p_pat": p_pat,
            "z_pat": z_pat,
            "rhs": rhs,
            "lhs_lits": count_raw_literals(r["lhs"]),
            "rhs_lits": count_raw_literals(r["rhs"]),
            "edit_cost": r["edit_cost"],
            "two_block": r["two_block_upper_bound"],
        })

    # Build STATIC_NODES, STEM_STATE, FORK_STATE
    static_nodes = [(0, 0)]  # index 0 unused sentinel
    for t in ordered_consts:
        if t[0] == "L":
            static_nodes.append((0, 0))
        elif t[0] == "S":
            static_nodes.append((0, const_to_id[t[1]]))
        elif t[0] == "F":
            static_nodes.append((const_to_id[t[1]], const_to_id[t[2]]))

    table_len = num_static + 1
    stem_state = [0] * table_len
    for t, tid in const_to_id.items():
        st = ("S", t)
        if st in const_to_id:
            stem_state[tid] = const_to_id[st]

    fork_state = [[0] * table_len for _ in range(table_len)]
    for t1, id1 in const_to_id.items():
        for t2, id2 in const_to_id.items():
            ft = ("F", t1, t2)
            if ft in const_to_id:
                fork_state[id1][id2] = const_to_id[ft]

    tmp_counter = [0]

    def fresh(prefix: str) -> str:
        tmp_counter[0] += 1
        return f"{prefix}_{tmp_counter[0]}"

    def emit_pat_match(pat, expr: str, to_free: list[str], conds: list[str], binds: list[str]):
        if is_const_native(pat):
            conds.append(f"if {expr} != {const_to_id[pat]} {{ break; }}")
        elif pat[0] == "V":
            binds.append(f"let {rust_var(pat[1])} = {expr};")
        elif pat[0] == "S":
            sub = fresh("s")
            conds.append(f"let Some({sub}) = vm.unpack_stem({expr}) else {{ break; }};")
            to_free.append(expr)
            emit_pat_match(pat[1], sub, to_free, conds, binds)
        elif pat[0] == "F":
            lvar = fresh("fl")
            rvar = fresh("fr")
            conds.append(f"let Some(({lvar}, {rvar})) = vm.unpack_fork({expr}) else {{ break; }};")
            to_free.append(expr)
            emit_pat_match(pat[1], lvar, to_free, conds, binds)
            emit_pat_match(pat[2], rvar, to_free, conds, binds)
        else:
            raise ValueError(pat)

    def emit_pure_stmts(n, stmts: list[str]) -> str:
        if is_const_native(n) and n in const_to_id:
            return f"{const_to_id[n]}u32"
        if n[0] == "L":
            return f"{const_to_id[('L',)]}u32"
        if n[0] == "V":
            return rust_var(n[1])
        if n[0] == "S":
            sub = emit_pure_stmts(n[1], stmts)
            tmp = fresh("n")
            stmts.append(f"let {tmp} = vm.mk_stem({sub});")
            return tmp
        if n[0] == "F":
            l = emit_pure_stmts(n[1], stmts)
            r = emit_pure_stmts(n[2], stmts)
            tmp = fresh("n")
            stmts.append(f"let {tmp} = vm.mk_fork({l}, {r});")
            return tmp
        raise ValueError(n)

    def compile_eval_plan(n):
        assert not is_pure_rhs(n)
        if n[0] == "S":
            stmts, conts, tf, tx = compile_eval_plan(n[1])
            return stmts, ["Cont::MakeStem"] + conts, tf, tx
        if n[0] == "F":
            a, b = n[1], n[2]
            pa, pb = is_pure_rhs(a), is_pure_rhs(b)
            if pa and not pb:
                pre: list[str] = []
                va = emit_pure_stmts(a, pre)
                stmts, conts, tf, tx = compile_eval_plan(b)
                return pre + stmts, [f"Cont::MakeForkWithLeft({va})"] + conts, tf, tx
            if not pa and pb:
                pre = []
                vb = emit_pure_stmts(b, pre)
                stmts, conts, tf, tx = compile_eval_plan(a)
                return pre + stmts, [f"Cont::MakeForkWithRight({vb})"] + conts, tf, tx
            stmts_b, conts_b, tf_b, tx_b = compile_eval_plan(b)
            stmts_a, conts_a, tf_a, tx_a = compile_eval_plan(a)
            return (
                stmts_b + stmts_a,
                ["Cont::MakeForkSaved"] + conts_b + [f"Cont::SaveAndApply({tf_b}, {tx_b})"] + conts_a,
                tf_a,
                tx_a,
            )
        if n[0] == "App":
            a, b = n[1], n[2]
            pa, pb = is_pure_rhs(a), is_pure_rhs(b)
            if pa and pb:
                pre = []
                va = emit_pure_stmts(a, pre)
                vb = emit_pure_stmts(b, pre)
                return pre, [], va, vb
            if pa and not pb:
                pre = []
                va = emit_pure_stmts(a, pre)
                stmts, conts, tf, tx = compile_eval_plan(b)
                return pre + stmts, [f"Cont::ApplyFunc({va})"] + conts, tf, tx
            if not pa and pb:
                pre = []
                vb = emit_pure_stmts(b, pre)
                stmts, conts, tf, tx = compile_eval_plan(a)
                return pre + stmts, [f"Cont::ApplyArg({vb})"] + conts, tf, tx
            stmts_b, conts_b, tf_b, tx_b = compile_eval_plan(b)
            stmts_a, conts_a, tf_a, tx_a = compile_eval_plan(a)
            return (
                stmts_b + stmts_a,
                ["Cont::ApplySaved"] + conts_b + [f"Cont::SaveAndApply({tf_b}, {tx_b})"] + conts_a,
                tf_a,
                tx_a,
            )
        raise ValueError(n)

    def emit_rule_block(out: list[str], r: dict, match_a: bool, indent: str):
        out.append(f"{indent}// Rule: {r['name']}")
        out.append(f"{indent}loop {{")
        to_free: list[str] = []
        conds: list[str] = []
        binds: list[str] = []
        if match_a:
            emit_pat_match(r["a_pat"], "a", to_free, conds, binds)
        emit_pat_match(r["p_pat"], "p", to_free, conds, binds)
        emit_pat_match(r["z_pat"], "z", to_free, conds, binds)
        for line in conds:
            out.append(f"{indent}    {line}")
        for line in binds:
            out.append(f"{indent}    {line}")
        for fexpr in to_free:
            out.append(f"{indent}    vm.free_node({fexpr});")
        out.append(f"{indent}    vm.record_rule(RuleId::{r['ident']});")
        rhs = r["rhs"]
        if is_pure_rhs(rhs):
            pre: list[str] = []
            val_expr = emit_pure_stmts(rhs, pre)
            for s in pre:
                out.append(f"{indent}    {s}")
            out.append(f"{indent}    return Step::Value({val_expr});")
        else:
            stmts, conts, tf, tx = compile_eval_plan(rhs)
            for s in stmts:
                out.append(f"{indent}    {s}")
            for c in conts:
                out.append(f"{indent}    vm.conts.push({c});")
            out.append(f"{indent}    return Step::TailApply({tf}, {tx});")
        out.append(f"{indent}}}")

    # Emit ltc/src/rules_gen.rs
    out = []
    out.append("// @generated by tools/gen_rules.py from Research/tree_calculus_intrinsic_edit_research.zip")
    out.append(f"// Source tree_calculus_edit_rules_129.json SHA-256: {EXPECTED_SHA256}")
    out.append("// DO NOT EDIT MANUALLY.")
    out.append("")
    out.append("use crate::vm::{Cont, NodeId, Step, Vm};")
    out.append("")
    out.append(f"pub const RULES_129_SHA256: &str = \"{EXPECTED_SHA256}\";")
    out.append(f"pub const NUM_STATIC_CONSTS: usize = {num_static};")
    out.append(f"pub const FIRST_DYNAMIC: NodeId = {first_dynamic};")
    out.append(f"pub const TAG_L: NodeId = {const_to_id[('L',)]};")
    out.append("")
    out.append(f"/// Static subtree-closed constant nodes for indices 0..={num_static} (0 unused sentinel).")
    out.append(f"pub const STATIC_NODES: [(u32, u32); {table_len}] = [")
    for idx, (l, r) in enumerate(static_nodes):
        comment = "unused sentinel" if idx == 0 else native_to_lsf(ordered_consts[idx - 1])
        out.append(f"    ({l}, {r}), // {idx}: {comment}")
    out.append("];")
    out.append("")
    out.append(f"/// O(1) bottom-up transition for S(x) when x < FIRST_DYNAMIC.")
    out.append(f"pub const STEM_STATE: [u8; {table_len}] = [")
    out.append("    " + ", ".join(str(x) for x in stem_state))
    out.append("];")
    out.append("")
    out.append(f"/// O(1) bottom-up transition for F(x, y) when x < FIRST_DYNAMIC && y < FIRST_DYNAMIC.")
    out.append(f"pub const FORK_STATE: [[u8; {table_len}]; {table_len}] = [")
    for row in fork_state:
        out.append("    [" + ", ".join(str(x) for x in row) + "],")
    out.append("];")
    out.append("")

    num_labels = len(parsed_rules) + 1
    out.append(f"pub const NUM_RULE_LABELS: usize = {num_labels};")
    out.append("")
    out.append("#[allow(non_camel_case_types)]")
    out.append("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]")
    out.append("#[repr(u8)]")
    out.append("pub enum RuleId {")
    for r in parsed_rules:
        out.append(f"    {r['ident']} = {r['idx']},")
    out.append(f"    Fallback = {len(parsed_rules)},")
    out.append("}")
    out.append("")
    out.append("pub const RULE_NAMES: [&str; NUM_RULE_LABELS] = [")
    for r in parsed_rules:
        out.append(f"    \"{r['name']}\",")
    out.append("    \"Fallback\",")
    out.append("];")
    out.append("")
    out.append("/// Exact primary ordered-forest edit distance per rule (tree_calculus_edit_rules_129.md).")
    out.append("pub const RULE_EDIT_COST: [u16; NUM_RULE_LABELS] = [")
    for r in parsed_rules:
        out.append(f"    {r['edit_cost']}, // {r['name']}")
    out.append("    4, // Fallback")
    out.append("];")
    out.append("")
    out.append("/// Verified two-block edit-cost upper bound per rule (tree_calculus_edit_rules_129.md).")
    out.append("pub const RULE_EDIT_TWO_BLOCK: [u16; NUM_RULE_LABELS] = [")
    for r in parsed_rules:
        out.append(f"    {r['two_block']}, // {r['name']}")
    out.append("    4, // Fallback")
    out.append("];")
    out.append("")
    out.append("/// Fixed right-side literal record allocations per rule.")
    out.append("pub const RULE_ALLOC_RECORDS: [u16; NUM_RULE_LABELS] = [")
    for r in parsed_rules:
        out.append(f"    {r['rhs_lits']}, // {r['name']}")
    out.append("    6, // Fallback")
    out.append("];")
    out.append("")
    out.append("/// Fixed left-side literal record reclamations per rule.")
    out.append("pub const RULE_RECLAIM_RECORDS: [u16; NUM_RULE_LABELS] = [")
    for r in parsed_rules:
        out.append(f"    {r['lhs_lits']}, // {r['name']}")
    out.append("    4, // Fallback")
    out.append("];")
    out.append("")

    by_closed_tag = defaultdict(list)
    generic_rules = []
    for r in parsed_rules:
        if r["a_const_id"] is not None:
            by_closed_tag[r["a_const_id"]].append(r)
        else:
            generic_rules.append(r)

    out.append("/// Dispatch `F(a, p) z` where `a`, `p`, and `z` are native normal forms.")
    out.append("/// The outer `F(a, p)` node has already been unpacked and freed by the caller.")
    out.append("#[allow(clippy::never_loop, unused_variables, unreachable_code)]")
    out.append("#[inline]")
    out.append("pub fn dispatch_apply(vm: &mut Vm, a: NodeId, p: NodeId, z: NodeId) -> Step {")
    out.append("    // 1. Closed-tag rules (O(1) register switch on canonical static NodeId)")
    out.append("    match a {")
    for tid in sorted(by_closed_tag.keys()):
        tag_desc = native_to_lsf(ordered_consts[tid - 1])
        out.append(f"        {tid} => {{ // {tag_desc}")
        for r in by_closed_tag[tid]:
            emit_rule_block(out, r, match_a=False, indent="            ")
        out.append("        }")
    out.append("        _ => {}")
    out.append("    }")
    out.append("")
    out.append("    // 2. Generic-head rules (Capture and Repeat)")
    for r in generic_rules:
        emit_rule_block(out, r, match_a=True, indent="    ")
    out.append("")
    out.append("    // 3. Canonical fallback: Δ a p z -> F(a, F(p, z))")
    out.append("    vm.record_rule(RuleId::Fallback);")
    out.append("    let inner = vm.mk_fork(p, z);")
    out.append("    Step::Value(vm.mk_fork(a, inner))")
    out.append("}")
    out.append("")

    rules_gen_path = repo_root / "ltc" / "src" / "rules_gen.rs"
    rules_gen_path.parent.mkdir(parents=True, exist_ok=True)
    rules_gen_path.write_text("\n".join(out), encoding="utf-8")
    print(f"Wrote {rules_gen_path} ({len(out)} lines)")

    # Generate ltc/std/tags.ltc purely using Δ and application (zero built-ins, zero lambdas!)
    closed_roles = {
        "I": ("L",),
        "B": ("L",),
        "RA": ("L",),
        "Erase": ("S", ("L",)),
        "C": ("S", ("S", ("L",))),
        "Copy": ("S", ("S", ("L",))),
        "Swap": ("F", ("S", ("L",)), ("L",)),
        "Pop": ("F", ("S", ("L",)), ("L",)),
        "Rot": ("F", ("S", ("L",)), ("L",)),
        "Lift": ("S", ("F", ("L",), ("L",))),
        "Unapply": ("S", ("S", ("S", ("L",)))),
        "OnLeft": ("F", ("F", ("L",), ("L",)), ("L",)),
        "OnStem": ("F", ("F", ("L",), ("L",)), ("L",)),
        "OnRight": ("F", ("S", ("L",)), ("S", ("L",))),
        "Eval": ("F", ("S", ("S", ("L",))), ("L",)),
        "Partial": ("F", ("S", ("S", ("L",))), ("L",)),
        "CaseEnv": ("S", ("F", ("L",), ("S", ("L",)))),
        "Unassociate": ("S", ("F", ("L",), ("S", ("L",)))),
        "UnitRight": ("S", ("F", ("L",), ("S", ("L",)))),
        "Case": ("S", ("F", ("S", ("L",)), ("L",))),
        "ObserveRoot": ("S", ("F", ("S", ("L",)), ("L",))),
        "Tensor": ("S", ("S", ("F", ("L",), ("L",)))),
        "Associate": ("S", ("S", ("F", ("L",), ("L",)))),
        "UnitLeft": ("S", ("S", ("F", ("L",), ("L",)))),
        "Interchange": ("S", ("S", ("S", ("S", ("L",))))),
        "Join": ("S", ("F", ("L",), ("L",))),
        "Rebuild": ("F", ("F", ("L",), ("L",)), ("S", ("L",))),
        "Delay": ("F", ("F", ("L",), ("L",)), ("S", ("L",))),
        "Inspect": ("S", ("S", ("S", ("S", ("S", ("L",)))))),
        "RepeatPrefix": ("F", ("L",), ("S", ("L",))),
        "RepeatHandoff": ("F", ("F", ("L",), ("S", ("L",))), ("L",)),
    }
    # Cross-check every role tag against rules.json!
    for r in parsed_rules:
        role = r["name"].split(".")[0]
        if role in closed_roles:
            assert closed_roles[role] == r["a_pat"], (role, closed_roles[role], r["a_pat"])

    unit_payload_roles = [
        "I", "Copy", "Lift", "Interchange", "Eval", "Swap", "Associate",
        "Unassociate", "Pop", "UnitLeft", "UnitRight", "Inspect", "Rebuild",
        "ObserveRoot",
    ]
    single_payload_roles = ["Erase", "Unapply", "OnLeft", "OnRight", "OnStem"]
    pair_payload_roles = ["B", "C", "Tensor", "Join", "Partial", "Delay"]

    std_lines = [
        "# Standard Library: Exact tag, maker, and operator definitions for the",
        "# 129-rule intrinsic_edit_capture_minimal_change calculus (native currying + two-clause Repeat).",
        f"# Generated from tree_calculus_edit_rules_129.json (SHA-256: {EXPECTED_SHA256})",
        "#",
        "# Written purely in Δ and application (zero built-ins, zero lambdas).",
        "#",
        "# Conventions:",
        "#   L, S, F       : ordinary aliases for Δ (`L = Δ`, `S x = Δ x`, `F x y = Δ x y`)",
        "#   tag_<Role>    : the closed native tag tree c_i",
        "#   mk_<Role>     : the literal maker Δ tag_i (`mk_<Role> p = F tag_i p` in 0 steps)",
        "#   <Role>        : unit-payload op (`Δ tag_i Δ`), single-payload maker (`mk_<Role>`),",
        "#                   or native-curried combinator (`Curry (mk_<Role>)`, etc.).",
        "",
        "# --- Basic constructor aliases (all literally Δ) ---",
        "def L = Δ",
        "def S = Δ",
        "def F = Δ",
        "",
        "# --- Closed native tags ---",
    ]
    for role in sorted(closed_roles.keys()):
        t = closed_roles[role]
        std_lines.append(f"def tag_{role} = {native_to_delta(t)}  # {native_to_lsf(t)}")

    std_lines.append("")
    std_lines.append("# --- Literal makers: S(tag_i) = Δ tag_i (zero contractions to attach payload) ---")
    for role in sorted(closed_roles.keys()):
        std_lines.append(f"def mk_{role} = Δ tag_{role}")

    std_lines.append("")
    std_lines.append("# --- Unit-payload operators: F(tag_i, L) = Δ tag_i Δ ---")
    for role in unit_payload_roles:
        std_lines.append(f"def {role} = Δ tag_{role} Δ")

    std_lines.append("")
    std_lines.append("# --- Single-payload operators (maker takes payload directly in 0 steps) ---")
    for role in single_payload_roles:
        std_lines.append(f"def {role} = mk_{role}")

    std_lines.append("")
    std_lines.append("# --- Generic native currying & packed RA ---")
    std_lines.append("# Curry f -> S(F(L, f)); Curry f x = Capture(f, x) in 0 steps; Capture(f, x) y -> f (F x y)")
    std_lines.append("def Curry = Δ tag_B (Δ Δ (Δ Δ))")
    std_lines.append("# RA x -> F(L, S(x)); RA x f -> f x")
    std_lines.append("def RA = Δ tag_B (Δ mk_RA Δ)")
    std_lines.append("")
    std_lines.append("# --- Native-curried pair-payload operators: S(F(L, mk_Op)) ---")
    std_lines.append("# Each is a closed native value; applying two args triggers Capture -> mk_Op (F a b).")
    for role in pair_payload_roles:
        std_lines.append(f"def {role} = Δ (Δ Δ mk_{role})")

    std_lines.append("")
    std_lines.append("# --- Curried 3-arg and 4-arg nested-pair operators ---")
    std_lines.extend([
        "# Rot f h g -> mk_Rot (F f (F h g)); Rot f h g x -> f (h (g x))",
        "norm def Rot = B Curry (B (B mk_Rot) Δ)",
        "# Case a b c -> mk_Case (F a (F b c))",
        "norm def Case = B Curry (B (B mk_Case) Δ)",
        "# CaseEnv e a b c -> mk_CaseEnv (F e (F a (F b c)))",
        "norm def CaseEnv = B (B (B Curry) (B (C B Δ) B)) (B (B mk_CaseEnv) Δ)",
        "",
        "# --- Two-clause native iteration (Repeat) ---",
        "# Repeat p -> F(F(F(L, S(L)), p), L); Repeat p x loops until p returns S(v)",
        "norm def Repeat = C (B Δ mk_RepeatPrefix) Δ",
    ])

    std_tags_path = repo_root / "ltc" / "std" / "tags.ltc"
    std_tags_path.parent.mkdir(parents=True, exist_ok=True)
    std_tags_path.write_text("\n".join(std_lines) + "\n", encoding="utf-8")
    print(f"Wrote {std_tags_path} ({len(std_lines)} lines)")


if __name__ == "__main__":
    main()
