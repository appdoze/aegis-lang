use aegis::mcp::run_mcp_stdio;
use aegis::sim::SimConfig;
use aegis::{
    run_audit_source, run_build_source, run_check_source, run_context_source, run_sim_source,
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
        "context" => cmd_context(&args[2..]),
        "sim" => cmd_sim(&args[2..]),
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
    eprintln!("Aegis AI-Native Verified Systems Compiler (v0.2.0)");
    eprintln!("Usage:");
    eprintln!("  aegis check <file.ag> [--spec <file.spec.ag>] [--impl-only] [--bce-lines] [--json]");
    eprintln!("  aegis audit-spec <file.ag> [--json]");
    eprintln!("  aegis context <file.ag> --fn <name> [--json]");
    eprintln!("  aegis sim <file.ag> --fn <name> [--seeds N] [--seed 0xHEX] [--fault-drop P] [--json]");
    eprintln!("  aegis build <file.ag> --out <dir> [--spec <file.spec.ag>] [--impl-only] [--emit-smt]");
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
    let file = &args[0];
    let mut spec_file: Option<String> = None;
    let mut impl_only = false;
    let mut bce_lines = false;
    let mut json_mode = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--spec" if i + 1 < args.len() => {
                spec_file = Some(args[i + 1].clone());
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
            "--json" => {
                json_mode = true;
                i += 1;
            }
            _ => i += 1,
        }
    }

    let src = read_text(file);
    let spec_src = spec_file.as_deref().map(read_text);
    let outcome = run_check_source(&src, spec_src.as_deref(), impl_only);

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
                    "PASS: verified {} function certificate(s), {} bounds check(s) elided ({} retained), {} checkfree fn(s), {} model(s) proved, {} axiom(s)",
                    r.kernel_verdicts.len(),
                    r.total_elided_bounds_checks,
                    r.retained_bounds_checks,
                    r.checkfree_functions.len(),
                    r.models_proved.len(),
                    r.axioms_used
                );
            }
        }
    }

    if !outcome.ok {
        process::exit(1);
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
    let file = &args[0];
    let mut out_dir = "target/aegis_out".to_string();
    let mut spec_file: Option<String> = None;
    let mut impl_only = false;
    let mut emit_smt = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--out" if i + 1 < args.len() => {
                out_dir = args[i + 1].clone();
                i += 2;
            }
            "--spec" if i + 1 < args.len() => {
                spec_file = Some(args[i + 1].clone());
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
            _ => i += 1,
        }
    }

    let src = read_text(file);
    let spec_src = spec_file.as_deref().map(read_text);

    match run_build_source(&src, spec_src.as_deref(), impl_only) {
        Ok((rust_code, receipt, smt2_map)) => {
            fs::create_dir_all(&out_dir).expect("create output dir");
            let rs_path = Path::new(&out_dir).join("generated.rs");
            let receipt_path = Path::new(&out_dir).join("trust.json");
            fs::write(&rs_path, rust_code).expect("write generated.rs");
            fs::write(&receipt_path, receipt.to_json().to_string_pretty())
                .expect("write trust.json");
            if emit_smt {
                for (fname, smt) in smt2_map {
                    let p = Path::new(&out_dir).join(format!("{}.smt2", fname));
                    fs::write(p, smt).expect("write smt2");
                }
            }
            println!(
                "BUILD OK: emitted {} and {} ({} elided bounds checks)",
                rs_path.display(),
                receipt_path.display(),
                receipt.total_elided_bounds_checks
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
