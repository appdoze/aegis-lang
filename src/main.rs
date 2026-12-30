use aegis::cache::ProofCache;
use aegis::manifest::AegisManifest;
use aegis::mcp::run_mcp_stdio;
use aegis::proptest::ProptestConfig;
use aegis::sim::SimConfig;
use aegis::smt_bridge::SolverMode;
use aegis::{
    run_audit_source, run_build_file, run_check_file_with_solver, run_context_source,
    run_proptest_source, run_sim_source, run_synth_invariants_source,
};
use std::env;
use std::fs;
use std::path::Path;
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(1);
    }

    match args[1].as_str() {
        "check" => cmd_check(&args[2..]),
        "audit-spec" => cmd_audit(&args[2..]),
        "proptest" => cmd_proptest(&args[2..]),
        "context" => cmd_context(&args[2..]),
        "sim" => cmd_sim(&args[2..]),
        "synth-invariant" => cmd_synth_invariant(&args[2..]),
        "cache" => cmd_cache(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "mcp" => {
            if let Err(e) = run_mcp_stdio() {
                eprintln!("mcp error: {}", e);
                process::exit(1);
            }
        }
        _ => {
            print_usage();
            process::exit(1);
        }
    }
}

fn print_usage() {
    eprintln!("Aegis AI-Native Verified Systems Compiler (v0.4.0)");
    eprintln!("Usage:");
    eprintln!("  aegis check <file.ag|--manifest aegis.toml> [--spec <file.spec.ag>] [--impl-only] [--bce-lines] [--solver builtin|auto|z3|cvc5] [--no-cache] [--json]");
    eprintln!("  aegis audit-spec <file.ag> [--json]");
    eprintln!("  aegis proptest <file.ag> [--fn <name>] [--cases N] [--json]");
    eprintln!("  aegis context <file.ag> --fn <name> [--json]");
    eprintln!("  aegis sim <file.ag> --fn <name> [--seeds N] [--seed 0xHEX] [--fault-drop P] [--json]");
    eprintln!("  aegis synth-invariant <file.ag> [--json]");
    eprintln!("  aegis cache [stats|clear] [--json]");
    eprintln!("  aegis build <file.ag|--manifest aegis.toml> --out <dir> [--spec <file.spec.ag>] [--impl-only] [--emit-smt] [--no-cache]");
    eprintln!("  aegis mcp");
}

fn read_text(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("failed to read '{}': {}", path, e);
        process::exit(1);
    })
}

fn cmd_check(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let mut entry_path: Option<std::path::PathBuf> = None;
    let mut spec_file: Option<std::path::PathBuf> = None;
    let mut impl_only = false;
    let mut bce_lines = false;
    let mut no_cache = false;
    let mut json_mode = false;
    let mut solver = SolverMode::Builtin;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" if i + 1 < args.len() => {
                let m = AegisManifest::load(Path::new(&args[i + 1])).unwrap_or_else(|e| {
                    eprintln!("manifest error: {}", e);
                    process::exit(1);
                });
                entry_path = Some(m.entry);
                spec_file = m.spec;
                impl_only = m.impl_only;
                solver = m.solver;
                i += 2;
            }
            "--spec" if i + 1 < args.len() => {
                spec_file = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--solver" if i + 1 < args.len() => {
                solver = SolverMode::parse(&args[i + 1]).unwrap_or_else(|| {
                    eprintln!("unknown solver '{}' (expected builtin, auto, z3, cvc5)", args[i + 1]);
                    process::exit(1);
                });
                i += 2;
            }
            "--impl-only" => {
                impl_only = true;
                i += 1;
            }
            "--bce-lines" => {
                bce_lines = true;
                i += 1;
            }
            "--no-cache" => {
                no_cache = true;
                i += 1;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            other if !other.starts_with("--") && entry_path.is_none() => {
                entry_path = Some(std::path::PathBuf::from(other));
                i += 1;
            }
            _ => i += 1,
        }
    }

    let entry = entry_path.unwrap_or_else(|| {
        print_usage();
        process::exit(1);
    });
    let default_cache = ProofCache::default_path();
    let cache_opt = if no_cache {
        None
    } else {
        Some(default_cache.as_path())
    };
    let outcome = run_check_file_with_solver(
        &entry,
        spec_file.as_deref(),
        impl_only,
        cache_opt,
        solver,
    );

    if json_mode {
        println!("{}", outcome.to_json().to_string_pretty());
    } else {
        for d in &outcome.diagnostics {
            println!("{}", d);
        }
        if bce_lines {
            if let Some(vrep) = &outcome.verify_report {
                println!("--bce-lines report:");
                for site in &vrep.bce_sites {
                    println!(
                        "  {}:{} [{}] {} `{}` -> {}",
                        site.line,
                        site.col,
                        site.fn_name,
                        site.kind,
                        site.expr,
                        if site.elided { "ELIDED" } else { "RETAINED" }
                    );
                }
            }
        }
        if outcome.ok {
            if let Some(r) = &outcome.receipt {
                println!(
                    "PASS: verified {} fn cert(s), {} bounds elided ({} retained), {} termination proof(s), {} overflow proof(s), {} checkfree fn(s), {} model(s), {} axiom(s), lowering_validated={}",
                    r.kernel_verdicts.len(),
                    r.total_elided_bounds_checks,
                    r.retained_bounds_checks,
                    r.termination_proofs,
                    r.overflow_checks_proved,
                    r.checkfree_functions.len(),
                    r.models_proved.len(),
                    r.axioms_used,
                    r.lowering_validated
                );
            }
        }
    }

    if !outcome.ok {
        process::exit(1);
    }
}

fn cmd_proptest(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let file = &args[0];
    let mut fn_filter: Option<String> = None;
    let mut cfg = ProptestConfig::default();
    let mut json_mode = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--fn" if i + 1 < args.len() => {
                fn_filter = Some(args[i + 1].clone());
                i += 2;
            }
            "--cases" if i + 1 < args.len() => {
                cfg.cases = args[i + 1].parse().unwrap_or(200);
                i += 2;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            _ => i += 1,
        }
    }
    let src = read_text(file);
    match run_proptest_source(&src, fn_filter.as_deref(), &cfg) {
        Ok(results) => {
            let any_fail = results.iter().any(|r| !r.passed);
            if json_mode {
                let arr = aegis::span::JsonValue::Arr(results.iter().map(|r| r.to_json()).collect());
                println!("{}", arr.to_string_pretty());
            } else {
                for r in &results {
                    if r.passed {
                        println!("PROPTEST PASS: {} ({} cases)", r.fn_name, r.cases_run);
                    } else {
                        println!(
                            "PROPTEST FAIL: {} (shrunk in {} step(s)): {}",
                            r.fn_name,
                            r.shrink_steps,
                            r.failure_reason.as_deref().unwrap_or("")
                        );
                        if let Some(fi) = &r.failing_inputs {
                            println!("  minimal counterexample: {:?}", fi);
                        }
                    }
                }
            }
            if any_fail {
                process::exit(1);
            }
        }
        Err(e) => {
            eprintln!("proptest error: {}", e);
            process::exit(1);
        }
    }
}

fn cmd_audit(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let file = &args[0];
    let json_mode = args.iter().any(|a| a == "--json");
    let src = read_text(file);

    match run_audit_source(&src) {
        Ok((results, diags)) => {
            if json_mode {
                let mut m = std::collections::BTreeMap::new();
                m.insert(
                    "results".into(),
                    aegis::span::JsonValue::Arr(results.iter().map(|r| r.to_json()).collect()),
                );
                m.insert(
                    "diagnostics".into(),
                    aegis::span::JsonValue::Arr(diags.iter().map(|d| d.to_json()).collect()),
                );
                println!("{}", aegis::span::JsonValue::Obj(m).to_string_pretty());
            } else {
                for r in &results {
                    println!(
                        "audit {}: {}/{} mutants killed ({:.0}%)",
                        r.fn_name, r.mutants_killed, r.mutants_tested, r.strength_pct
                    );
                }
                for d in &diags {
                    println!("{}", d);
                }
            }
        }
        Err(d) => {
            eprintln!("{}", d);
            process::exit(1);
        }
    }
}

fn cmd_context(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let file = &args[0];
    let mut fn_name = String::new();
    let mut json_mode = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--fn" if i + 1 < args.len() => {
                fn_name = args[i + 1].clone();
                i += 2;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            _ => i += 1,
        }
    }
    let src = read_text(file);
    match run_context_source(&src, &fn_name) {
        Ok(slice) => {
            if json_mode {
                println!("{}", slice.to_json().to_string_pretty());
            } else {
                println!("{}", slice.slice_text);
                println!(
                    "// Context reduced by {:.1}% ({} -> {} bytes)",
                    slice.reduction_pct, slice.full_source_bytes, slice.slice_bytes
                );
            }
        }
        Err(e) => {
            eprintln!("context error: {}", e);
            process::exit(1);
        }
    }
}

fn cmd_sim(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let file = &args[0];
    let mut fn_name = String::new();
    let mut cfg = SimConfig::default();
    let mut json_mode = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--fn" if i + 1 < args.len() => {
                fn_name = args[i + 1].clone();
                i += 2;
            }
            "--seeds" if i + 1 < args.len() => {
                cfg.seeds = args[i + 1].parse().unwrap_or(20);
                i += 2;
            }
            "--seed" if i + 1 < args.len() => {
                let s = args[i + 1].trim_start_matches("0x");
                cfg.start_seed = u64::from_str_radix(s, 16).unwrap_or(cfg.start_seed);
                cfg.seeds = 1;
                i += 2;
            }
            "--fault-drop" if i + 1 < args.len() => {
                cfg.fault_drop_rate = args[i + 1].parse().unwrap_or(0.15);
                i += 2;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            _ => i += 1,
        }
    }
    let src = read_text(file);
    match run_sim_source(&src, &fn_name, &cfg) {
        Ok(out) => {
            if json_mode {
                println!("{}", out.to_json().to_string_pretty());
            } else if out.passed {
                println!(
                    "SIM PASS: {} passed {} deterministic seed(s)",
                    out.fn_name, out.seeds_run
                );
            } else {
                println!(
                    "SIM FAIL: {} failed on seed 0x{:x}: {}",
                    out.fn_name,
                    out.failing_seed.unwrap_or(0),
                    out.failure_reason.unwrap_or_default()
                );
                for ev in &out.trace {
                    println!("  event: {}", ev);
                }
                process::exit(1);
            }
        }
        Err(e) => {
            eprintln!("sim error: {}", e);
            process::exit(1);
        }
    }
}

fn cmd_build(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let mut entry_path: Option<std::path::PathBuf> = None;
    let mut manifest_opt: Option<AegisManifest> = None;
    let mut out_dir = "target/aegis_out".to_string();
    let mut spec_file: Option<std::path::PathBuf> = None;
    let mut impl_only = false;
    let mut emit_smt = false;
    let mut no_cache = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" if i + 1 < args.len() => {
                let m = AegisManifest::load(Path::new(&args[i + 1])).unwrap_or_else(|e| {
                    eprintln!("manifest error: {}", e);
                    process::exit(1);
                });
                entry_path = Some(m.entry.clone());
                spec_file = m.spec.clone();
                impl_only = m.impl_only;
                manifest_opt = Some(m);
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out_dir = args[i + 1].clone();
                i += 2;
            }
            "--spec" if i + 1 < args.len() => {
                spec_file = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--impl-only" => {
                impl_only = true;
                i += 1;
            }
            "--emit-smt" => {
                emit_smt = true;
                i += 1;
            }
            "--no-cache" => {
                no_cache = true;
                i += 1;
            }
            other if !other.starts_with("--") && entry_path.is_none() => {
                entry_path = Some(std::path::PathBuf::from(other));
                i += 1;
            }
            _ => i += 1,
        }
    }

    let file = entry_path.unwrap_or_else(|| {
        print_usage();
        process::exit(1);
    });
    let default_cache = ProofCache::default_path();
    let cache_opt = if no_cache {
        None
    } else {
        Some(default_cache.as_path())
    };

    match run_build_file(&file, spec_file.as_deref(), impl_only, cache_opt) {
        Ok((rust_code, receipt, smt2_map)) => {
            fs::create_dir_all(&out_dir).expect("create output dir");
            let rs_path = Path::new(&out_dir).join("generated.rs");
            let receipt_path = Path::new(&out_dir).join("trust.json");
            fs::write(&rs_path, rust_code).expect("write generated.rs");
            fs::write(&receipt_path, receipt.to_json().to_string_pretty())
                .expect("write trust.json");
            if let Some(m) = manifest_opt {
                let cargo_path = Path::new(&out_dir).join("Cargo.toml");
                fs::write(cargo_path, m.emit_cargo_toml()).expect("write Cargo.toml");
            }
            if emit_smt {
                for (fname, smt) in smt2_map {
                    let p = Path::new(&out_dir).join(format!("{}.smt2", fname));
                    fs::write(p, smt).expect("write smt2");
                }
            }
            println!(
                "BUILD OK: emitted {} and {} ({} elided bounds, {} termination proofs, {} overflow proofs, lowering_validated={})",
                rs_path.display(),
                receipt_path.display(),
                receipt.total_elided_bounds_checks,
                receipt.termination_proofs,
                receipt.overflow_checks_proved,
                receipt.lowering_validated
            );
        }
        Err(outcome) => {
            for d in &outcome.diagnostics {
                eprintln!("{}", d);
            }
            process::exit(1);
        }
    }
}

fn cmd_synth_invariant(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let file = &args[0];
    let json_mode = args.iter().any(|a| a == "--json");
    let src = read_text(file);
    match run_synth_invariants_source(&src) {
        Ok(invs) => {
            if json_mode {
                let mut arr = Vec::new();
                for (fn_name, line, inv) in invs {
                    let mut m = std::collections::BTreeMap::new();
                    m.insert("function".into(), aegis::span::JsonValue::Str(fn_name));
                    m.insert("line".into(), aegis::span::JsonValue::Int(line as i64));
                    m.insert("invariant".into(), aegis::span::JsonValue::Str(inv));
                    arr.push(aegis::span::JsonValue::Obj(m));
                }
                println!(
                    "{}",
                    aegis::span::JsonValue::Arr(arr).to_string_pretty()
                );
            } else if invs.is_empty() {
                println!("No synthesizable while-loop invariants found.");
            } else {
                for (fn_name, line, inv) in invs {
                    println!("{}:{} [{}] invariant {{ {} }}", file, line, fn_name, inv);
                }
            }
        }
        Err(d) => {
            eprintln!("{}", d);
            process::exit(1);
        }
    }
}

fn cmd_cache(args: &[String]) {
    let sub = args.first().map(|s| s.as_str()).unwrap_or("stats");
    let json_mode = args.iter().any(|a| a == "--json");
    let path = ProofCache::default_path();
    match sub {
        "clear" => {
            if let Err(e) = ProofCache::clear(&path) {
                eprintln!("failed to clear cache: {}", e);
                process::exit(1);
            }
            if json_mode {
                println!("{{\"cleared\": true}}");
            } else {
                println!("Cleared proof cache at {}", path.display());
            }
        }
        _ => {
            let cache = ProofCache::load(&path);
            if json_mode {
                println!("{}", cache.to_json().to_string_pretty());
            } else {
                println!(
                    "Proof cache ({}): {} cached kernel certificate(s)",
                    path.display(),
                    cache.len()
                );
            }
        }
    }
}
