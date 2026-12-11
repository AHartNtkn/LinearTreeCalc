use ltc::{
    decode_raw, encode_raw, LoadedModule, Loader, RawTerm, RunConfig, RunStats, Vm,
    RULES_129_SHA256,
};
use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use std::process;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Raw,
    Lsf,
    Hex,
    Nat,
    Bool,
    List,
}

impl OutputFormat {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "raw" => Ok(Self::Raw),
            "lsf" => Ok(Self::Lsf),
            "hex" => Ok(Self::Hex),
            "nat" => Ok(Self::Nat),
            "bool" => Ok(Self::Bool),
            "list" => Ok(Self::List),
            _ => Err(format!(
                "unknown format `{}` (expected raw, lsf, hex, nat, bool, or list)",
                s
            )),
        }
    }
}

fn format_term(t: &RawTerm, fmt: OutputFormat) -> String {
    match fmt {
        OutputFormat::Raw => t.format_raw(),
        OutputFormat::Lsf => t.format_lsf(),
        OutputFormat::Hex => bytes_to_hex(&encode_raw(t)),
        OutputFormat::Nat => match t.as_nat() {
            Some(n) => n.to_string(),
            None => format!("<not a nat: {}>", t.format_raw()),
        },
        OutputFormat::Bool => match t.as_bool() {
            Some(b) => b.to_string(),
            None => format!("<not a bool: {}>", t.format_raw()),
        },
        OutputFormat::List => match t.as_list() {
            Some(items) => {
                let parts: Vec<String> = items.into_iter().map(|i| i.format_lsf()).collect();
                format!("[{}]", parts.join(", "))
            }
            None => format!("<not a list: {}>", t.format_raw()),
        },
    }
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, String> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    if clean.len() % 2 != 0 {
        return Err("hex string must have an even number of digits".to_string());
    }
    let mut out = Vec::with_capacity(clean.len() / 2);
    for i in (0..clean.len()).step_by(2) {
        let byte = u8::from_str_radix(&clean[i..i + 2], 16)
            .map_err(|_| format!("invalid hex byte `{}`", &clean[i..i + 2]))?;
        out.push(byte);
    }
    Ok(out)
}

fn print_stats(stats: &RunStats, elapsed_ns: u128, term: &RawTerm) {
    let secs = (elapsed_ns as f64) / 1e9;
    let rate = if secs > 0.0 {
        (stats.steps as f64) / secs / 1e6
    } else {
        0.0
    };
    eprintln!(
        "--- stats: {} steps | {:.3} ms ({:.2} Msteps/s) | peak {} arena nodes | result {} records ---",
        stats.steps,
        (elapsed_ns as f64) / 1e6,
        rate,
        stats.peak_live_nodes,
        term.record_count(),
    );
    if let (Some(e1), Some(e2)) = (stats.intrinsic_edit_cost(), stats.two_block_edit_cost()) {
        eprintln!(
            "    intrinsic edit cost: primary={}, two-block={}",
            e1, e2
        );
    }
    if let (Some(a), Some(d)) = (
        stats.physical_alloc_records(),
        stats.physical_reclaim_records(),
    ) {
        eprintln!(
            "    physical record budget: +{} allocated, -{} reclaimed",
            a, d
        );
        let top = stats.top_rules();
        if !top.is_empty() {
            let preview: Vec<String> = top
                .iter()
                .take(8)
                .map(|(name, cnt)| format!("{}={}", name, cnt))
                .collect();
            eprintln!("    top rules: {}", preview.join(", "));
        }
    }
}

fn print_usage() {
    eprintln!(
        "ltc — 129-rule intrinsic-edit linear tree calculus (SHA-256: {}..)",
        &RULES_129_SHA256[..12]
    );
    eprintln!();
    eprintln!("Usage:");
    eprintln!("  ltc run <file.ltc> [--entry <name>] [--format raw|lsf|hex|nat|bool|list] [--stats] [--max-steps N] [-L <dir>]");
    eprintln!("  ltc eval <expr> [-m <module>] [--format raw|lsf|hex|nat|bool|list] [--stats] [--max-steps N] [-L <dir>]");
    eprintln!("  ltc inspect <file.ltc> [def_name] [--format raw|lsf|hex] [-L <dir>]");
    eprintln!("  ltc encode (<file.ltc> <def_name> | --expr <expr>) [--norm] [-o <out.bin>] [-L <dir>]");
    eprintln!("  ltc decode (<in.bin> | --hex <hex>) [--format raw|lsf|nat|bool|list] [--eval] [--stats] [--max-steps N]");
    eprintln!("  ltc repl [-L <dir>]");
    eprintln!("  ltc bench");
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }

    let res = match args[0].as_str() {
        "run" => cmd_run(&args[1..]),
        "eval" => cmd_eval(&args[1..]),
        "inspect" => cmd_inspect(&args[1..]),
        "encode" => cmd_encode(&args[1..]),
        "decode" => cmd_decode(&args[1..]),
        "repl" => cmd_repl(&args[1..]),
        "bench" => cmd_bench(),
        other => Err(format!("unknown subcommand `{}` (try `ltc --help`)", other)),
    };

    if let Err(msg) = res {
        eprintln!("error: {}", msg);
        process::exit(1);
    }
}

fn cmd_run(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut entry: Option<String> = None;
    let mut fmt = OutputFormat::Raw;
    let mut show_stats = false;
    let mut max_steps: Option<u64> = None;
    let mut lib_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" | "-e" => {
                i += 1;
                entry = Some(args.get(i).ok_or("missing argument for --entry")?.clone());
            }
            "--format" | "-f" => {
                i += 1;
                fmt = OutputFormat::parse(args.get(i).ok_or("missing argument for --format")?)?;
            }
            "--stats" => show_stats = true,
            "--max-steps" => {
                i += 1;
                let s = args.get(i).ok_or("missing argument for --max-steps")?;
                max_steps = Some(s.parse().map_err(|_| format!("invalid --max-steps `{}`", s))?);
            }
            "-L" => {
                i += 1;
                lib_dirs.push(PathBuf::from(args.get(i).ok_or("missing argument for -L")?));
            }
            s if s.starts_with('-') => return Err(format!("unknown flag `{}`", s)),
            s => {
                if file.is_some() {
                    return Err(format!("unexpected extra argument `{}`", s));
                }
                file = Some(s.to_string());
            }
        }
        i += 1;
    }

    let file = file.ok_or("usage: ltc run <file.ltc>")?;
    let mut loader = Loader::new();
    for d in lib_dirs {
        loader.add_search_path(d);
    }
    let loaded = loader.load_file(&file)?;
    let mut vm = Vm::new();
    let cfg = RunConfig {
        max_steps,
        track_histogram: show_stats,
    };

    if let Some(name) = entry {
        let term = loaded
            .defs
            .get(&name)
            .ok_or_else(|| format!("entry definition `{}` not found in `{}`", name, file))?;
        let t0 = Instant::now();
        let (out, stats) = vm.eval(term, &cfg).map_err(|e| e.to_string())?;
        let dt = t0.elapsed().as_nanos();
        println!("{}", format_term(&out, fmt));
        if show_stats {
            print_stats(&stats, dt, &out);
        }
        return Ok(());
    }

    if !loaded.evals.is_empty() {
        for expr in &loaded.evals {
            let t0 = Instant::now();
            let (out, stats) = vm.eval(expr, &cfg).map_err(|e| e.to_string())?;
            let dt = t0.elapsed().as_nanos();
            println!("{}", format_term(&out, fmt));
            if show_stats {
                print_stats(&stats, dt, &out);
            }
        }
        return Ok(());
    }

    if let Some(main_term) = loaded.defs.get("main") {
        let t0 = Instant::now();
        let (out, stats) = vm.eval(main_term, &cfg).map_err(|e| e.to_string())?;
        let dt = t0.elapsed().as_nanos();
        println!("{}", format_term(&out, fmt));
        if show_stats {
            print_stats(&stats, dt, &out);
        }
        return Ok(());
    }

    Err(format!(
        "`{}` has no `eval` statements and no `main` definition (pass `--entry <name>`)",
        file
    ))
}

fn cmd_eval(args: &[String]) -> Result<(), String> {
    let mut expr_str: Option<String> = None;
    let mut modules: Vec<String> = Vec::new();
    let mut fmt = OutputFormat::Raw;
    let mut show_stats = false;
    let mut max_steps: Option<u64> = None;
    let mut lib_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-m" | "--module" => {
                i += 1;
                modules.push(args.get(i).ok_or("missing argument for -m")?.clone());
            }
            "--format" | "-f" => {
                i += 1;
                fmt = OutputFormat::parse(args.get(i).ok_or("missing argument for --format")?)?;
            }
            "--stats" => show_stats = true,
            "--max-steps" => {
                i += 1;
                let s = args.get(i).ok_or("missing argument for --max-steps")?;
                max_steps = Some(s.parse().map_err(|_| format!("invalid --max-steps `{}`", s))?);
            }
            "-L" => {
                i += 1;
                lib_dirs.push(PathBuf::from(args.get(i).ok_or("missing argument for -L")?));
            }
            s if s.starts_with('-') => return Err(format!("unknown flag `{}`", s)),
            s => {
                if expr_str.is_some() {
                    return Err(format!("unexpected extra argument `{}`", s));
                }
                expr_str = Some(s.to_string());
            }
        }
        i += 1;
    }

    let expr_str = expr_str.ok_or("usage: ltc eval <expr>")?;
    let mut loader = Loader::new();
    for d in lib_dirs {
        loader.add_search_path(d);
    }
    let mut env = LoadedModule::default();
    if modules.is_empty() {
        loader.exec_source_into("from std/prelude import *\n", None, &mut env)?;
    } else {
        for m in modules {
            loader.exec_source_into(&format!("from {} import *\n", m), None, &mut env)?;
        }
    }

    let raw = loader.compile_expr_str(&expr_str, &env)?;
    let mut vm = Vm::new();
    let cfg = RunConfig {
        max_steps,
        track_histogram: show_stats,
    };
    let t0 = Instant::now();
    let (out, stats) = vm.eval(&raw, &cfg).map_err(|e| e.to_string())?;
    let dt = t0.elapsed().as_nanos();
    println!("{}", format_term(&out, fmt));
    if show_stats {
        print_stats(&stats, dt, &out);
    }
    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut def_name: Option<String> = None;
    let mut fmt = OutputFormat::Raw;
    let mut lib_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" | "-f" => {
                i += 1;
                fmt = OutputFormat::parse(args.get(i).ok_or("missing argument for --format")?)?;
            }
            "-L" => {
                i += 1;
                lib_dirs.push(PathBuf::from(args.get(i).ok_or("missing argument for -L")?));
            }
            s if s.starts_with('-') => return Err(format!("unknown flag `{}`", s)),
            s => {
                if file.is_none() {
                    file = Some(s.to_string());
                } else if def_name.is_none() {
                    def_name = Some(s.to_string());
                } else {
                    return Err(format!("unexpected extra argument `{}`", s));
                }
            }
        }
        i += 1;
    }

    let file = file.ok_or("usage: ltc inspect <file.ltc> [def_name]")?;
    let mut loader = Loader::new();
    for d in lib_dirs {
        loader.add_search_path(d);
    }
    let loaded = loader.load_file(&file)?;

    if let Some(name) = def_name {
        let term = loaded
            .defs
            .get(&name)
            .ok_or_else(|| format!("definition `{}` not found in `{}`", name, file))?;
        let bytes = encode_raw(term);
        println!("def {}", name);
        println!(
            "  records:   {} ({} internal apps)",
            term.record_count(),
            term.internal_nodes()
        );
        if let Some((nu, leaves)) = term.native_metrics() {
            println!(
                "  native:    yes (nu={}, leaves={}, copy_work={})",
                nu,
                leaves,
                2 * nu - leaves
            );
        } else {
            println!("  native:    no (contains active applications)");
        }
        println!(
            "  catalan:   {} bytes (hex: {})",
            bytes.len(),
            bytes_to_hex(&bytes)
        );
        println!("  tree:      {}", format_term(term, fmt));
    } else {
        for name in &loaded.def_order {
            if let Some(term) = loaded.defs.get(name) {
                let kind = if term.is_native() { "native" } else { "active" };
                println!(
                    "{:24} {:6} records={:<6} apps={}",
                    name,
                    kind,
                    term.record_count(),
                    term.internal_nodes()
                );
            }
        }
    }
    Ok(())
}

fn cmd_encode(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut def_name: Option<String> = None;
    let mut expr_str: Option<String> = None;
    let mut normalize = false;
    let mut out_path: Option<PathBuf> = None;
    let mut lib_dirs: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--expr" | "-e" => {
                i += 1;
                expr_str = Some(args.get(i).ok_or("missing argument for --expr")?.clone());
            }
            "--norm" => normalize = true,
            "-o" | "--output" => {
                i += 1;
                out_path = Some(PathBuf::from(args.get(i).ok_or("missing argument for -o")?));
            }
            "-L" => {
                i += 1;
                lib_dirs.push(PathBuf::from(args.get(i).ok_or("missing argument for -L")?));
            }
            s if s.starts_with('-') => return Err(format!("unknown flag `{}`", s)),
            s => {
                if file.is_none() {
                    file = Some(s.to_string());
                } else if def_name.is_none() {
                    def_name = Some(s.to_string());
                } else {
                    return Err(format!("unexpected extra argument `{}`", s));
                }
            }
        }
        i += 1;
    }

    let mut loader = Loader::new();
    for d in lib_dirs {
        loader.add_search_path(d);
    }

    let mut term = if let Some(expr) = expr_str {
        let mut env = LoadedModule::default();
        loader.exec_source_into("from std/prelude import *\n", None, &mut env)?;
        loader.compile_expr_str(&expr, &env)?
    } else {
        let f = file.ok_or("usage: ltc encode (<file.ltc> <def_name> | --expr <expr>)")?;
        let d = def_name.ok_or("missing definition name")?;
        let loaded = loader.load_file(&f)?;
        loaded
            .defs
            .get(&d)
            .ok_or_else(|| format!("definition `{}` not found in `{}`", d, f))?
            .clone()
    };

    if normalize {
        let (norm, _) = Vm::new()
            .eval(&term, &RunConfig::default())
            .map_err(|e| e.to_string())?;
        term = norm;
    }

    let bytes = encode_raw(&term);
    if let Some(p) = out_path {
        fs::write(&p, &bytes).map_err(|e| format!("failed to write `{}`: {}", p.display(), e))?;
        eprintln!(
            "wrote {} bytes ({} records) to {}",
            bytes.len(),
            term.record_count(),
            p.display()
        );
    } else {
        println!("{}", bytes_to_hex(&bytes));
    }
    Ok(())
}

fn cmd_decode(args: &[String]) -> Result<(), String> {
    let mut in_file: Option<String> = None;
    let mut hex_str: Option<String> = None;
    let mut fmt = OutputFormat::Raw;
    let mut do_eval = false;
    let mut show_stats = false;
    let mut max_steps: Option<u64> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--hex" => {
                i += 1;
                hex_str = Some(args.get(i).ok_or("missing argument for --hex")?.clone());
            }
            "--format" | "-f" => {
                i += 1;
                fmt = OutputFormat::parse(args.get(i).ok_or("missing argument for --format")?)?;
            }
            "--eval" => do_eval = true,
            "--stats" => show_stats = true,
            "--max-steps" => {
                i += 1;
                let s = args.get(i).ok_or("missing argument for --max-steps")?;
                max_steps = Some(s.parse().map_err(|_| format!("invalid --max-steps `{}`", s))?);
            }
            s if s.starts_with('-') => return Err(format!("unknown flag `{}`", s)),
            s => {
                if in_file.is_some() {
                    return Err(format!("unexpected extra argument `{}`", s));
                }
                in_file = Some(s.to_string());
            }
        }
        i += 1;
    }

    let bytes = if let Some(h) = hex_str {
        hex_to_bytes(&h)?
    } else if let Some(f) = in_file {
        fs::read(&f).map_err(|e| format!("failed to read `{}`: {}", f, e))?
    } else {
        return Err("usage: ltc decode (<in.bin> | --hex <hex>)".to_string());
    };

    let tree = decode_raw(&bytes);
    if do_eval {
        let mut vm = Vm::new();
        let cfg = RunConfig {
            max_steps,
            track_histogram: show_stats,
        };
        let t0 = Instant::now();
        let (out, stats) = vm.eval(&tree, &cfg).map_err(|e| e.to_string())?;
        let dt = t0.elapsed().as_nanos();
        println!("{}", format_term(&out, fmt));
        if show_stats {
            print_stats(&stats, dt, &out);
        }
    } else {
        println!("{}", format_term(&tree, fmt));
    }
    Ok(())
}

fn cmd_repl(args: &[String]) -> Result<(), String> {
    let mut loader = Loader::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "-L" {
            i += 1;
            loader.add_search_path(PathBuf::from(args.get(i).ok_or("missing argument for -L")?));
        } else {
            return Err(format!("unknown flag `{}`", args[i]));
        }
        i += 1;
    }

    let mut env = LoadedModule::default();
    loader.exec_source_into("from std/prelude import *\n", None, &mut env)?;
    let mut vm = Vm::new();
    let mut fmt = OutputFormat::Raw;
    let mut show_stats = false;

    println!("ltc REPL — 129-rule intrinsic-edit calculus (std/prelude loaded). Type :help for commands.");
    let stdin = io::stdin();
    let mut stdout = io::stdout();
    let mut line = String::new();

    loop {
        print!("ltc> ");
        stdout.flush().ok();
        line.clear();
        let n = stdin.lock().read_line(&mut line).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if let Some(cmd) = trimmed.strip_prefix(':') {
            let parts: Vec<&str> = cmd.split_whitespace().collect();
            match parts.first().copied().unwrap_or("") {
                "q" | "quit" | "exit" => break,
                "help" | "h" => {
                    println!("Commands:");
                    println!("  :format <raw|lsf|hex|nat|bool|list>  change output format");
                    println!("  :stats                               toggle step/allocation stats");
                    println!("  :tree <name>                         inspect definition without reducing");
                    println!("  :hex <expr>                          bijective Catalan hex of normalized expr");
                    println!("  :decode <hex>                        decode Catalan hex into a raw tree");
                    println!("  :quit                                exit REPL");
                }
                "format" | "fmt" => {
                    if let Some(f) = parts.get(1) {
                        match OutputFormat::parse(f) {
                            Ok(new_fmt) => {
                                fmt = new_fmt;
                                println!("format set to {}", f);
                            }
                            Err(e) => println!("error: {}", e),
                        }
                    } else {
                        println!("usage: :format <raw|lsf|hex|nat|bool|list>");
                    }
                }
                "stats" => {
                    show_stats = !show_stats;
                    println!("stats: {}", if show_stats { "on" } else { "off" });
                }
                "tree" => {
                    if let Some(name) = parts.get(1) {
                        if let Some(t) = env.defs.get(*name) {
                            println!(
                                "{} ({} records, native={}): {}",
                                name,
                                t.record_count(),
                                t.is_native(),
                                format_term(t, fmt)
                            );
                        } else {
                            println!("undefined `{}`", name);
                        }
                    } else {
                        println!("usage: :tree <name>");
                    }
                }
                "hex" => {
                    let expr = cmd.strip_prefix("hex").unwrap_or("").trim();
                    match loader.compile_expr_str(expr, &env) {
                        Ok(raw) => match vm.eval(&raw, &RunConfig::default()) {
                            Ok((out, _)) => println!("{}", bytes_to_hex(&encode_raw(&out))),
                            Err(e) => println!("error: {}", e),
                        },
                        Err(e) => println!("error: {}", e),
                    }
                }
                "decode" => {
                    let h = cmd.strip_prefix("decode").unwrap_or("").trim();
                    match hex_to_bytes(h) {
                        Ok(b) => println!("{}", format_term(&decode_raw(&b), fmt)),
                        Err(e) => println!("error: {}", e),
                    }
                }
                other => println!("unknown command `:{}` (try :help)", other),
            }
            continue;
        }

        let is_stmt = trimmed.starts_with("def ")
            || trimmed.starts_with("norm ")
            || trimmed.starts_with("import ")
            || trimmed.starts_with("from ")
            || trimmed.starts_with("eval ");

        if is_stmt {
            let prev_evals = env.evals.len();
            match loader.exec_source_into(trimmed, None, &mut env) {
                Ok(()) => {
                    if env.evals.len() > prev_evals {
                        let cfg = RunConfig {
                            max_steps: None,
                            track_histogram: show_stats,
                        };
                        for expr in env.evals.drain(prev_evals..) {
                            let t0 = Instant::now();
                            match vm.eval(&expr, &cfg) {
                                Ok((out, stats)) => {
                                    let dt = t0.elapsed().as_nanos();
                                    println!("{}", format_term(&out, fmt));
                                    if show_stats {
                                        print_stats(&stats, dt, &out);
                                    }
                                }
                                Err(e) => println!("error: {}", e),
                            }
                        }
                    }
                }
                Err(e) => println!("error: {}", e),
            }
        } else {
            match loader.compile_expr_str(trimmed, &env) {
                Ok(raw) => {
                    let cfg = RunConfig {
                        max_steps: None,
                        track_histogram: show_stats,
                    };
                    let t0 = Instant::now();
                    match vm.eval(&raw, &cfg) {
                        Ok((out, stats)) => {
                            let dt = t0.elapsed().as_nanos();
                            println!("{}", format_term(&out, fmt));
                            if show_stats {
                                print_stats(&stats, dt, &out);
                            }
                        }
                        Err(e) => println!("error: {}", e),
                    }
                }
                Err(e) => println!("error: {}", e),
            }
        }
    }
    Ok(())
}

fn cmd_bench() -> Result<(), String> {
    let mut loader = Loader::new();
    let src = r#"
from std/prelude import *

# Build a full binary tree of depth d via Repeat on F(d, tree)
norm def full_step =
  B (Unapply
      (C (C (C case_env stop)
            (B (C (B (B cont) F)) Copy))
         (drop2 stop)))
    Swap

norm def mk_full = B (loop full_step) (C F Δ)

def bench_copy_full14 = Copy (mk_full (Δ (Δ (Δ (Δ n10)))))
def bench_size_full13 = tree_size (mk_full (Δ (Δ (Δ n10))))
def bench_mul_50_50 = mul (mul n5 n10) (mul n5 n10)
def bench_add_500_500 = add (mul n5 (mul n10 n10)) (mul n5 (mul n10 n10))
"#;
    let env = loader.compile_source(src, None)?;
    let mut vm = Vm::new();
    let cfg = RunConfig {
        max_steps: None,
        track_histogram: false,
    };

    for name in [
        "bench_copy_full14",
        "bench_size_full13",
        "bench_mul_50_50",
        "bench_add_500_500",
    ] {
        let term = env.defs.get(name).unwrap();
        let t0 = Instant::now();
        let (out, stats) = vm.eval(term, &cfg).map_err(|e| e.to_string())?;
        let dt = t0.elapsed();
        let msteps = (stats.steps as f64) / dt.as_secs_f64() / 1e6;
        println!(
            "{:24} {:>10} steps | {:>7.2} ms | {:>6.2} Msteps/s | peak {:>6} nodes | out {} records",
            name,
            stats.steps,
            dt.as_secs_f64() * 1e3,
            msteps,
            stats.peak_live_nodes,
            out.record_count()
        );
    }
    Ok(())
}
