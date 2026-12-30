pub mod ast;
pub mod auditor;
pub mod cache;
pub mod checker;
pub mod codegen;
pub mod context;
pub mod hash;
pub mod kernel;
pub mod lexer;
pub mod manifest;
pub mod mcp;
pub mod parser;
pub mod proptest;
pub mod sim;
pub mod smt_bridge;
pub mod span;
pub mod verifier;

use crate::ast::{Item, Program};
use crate::auditor::{audit_specs, SpecAuditResult};
use crate::cache::ProofCache;
use crate::checker::check_l0_l1;
use crate::codegen::{emit_rust, validate_lowering};
use crate::context::{build_context_slice, ContextSlice};
use crate::hash::sha256_hex;
use crate::kernel::TrustReceipt;
use crate::parser::parse_program;
use crate::proptest::{run_proptests, ProptestConfig, ProptestResult};
use crate::sim::{run_simulation, SimConfig, SimOutcome};
use crate::smt_bridge::SolverMode;
use crate::span::{Diagnostic, JsonValue, Severity, Span};
use crate::verifier::{
    enforce_spec_lock, merge_specs_into_program, synthesize_invariants_for_program,
    verify_l2_l3_with_solver, VerifyReport,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct FullCheckOutcome {
    pub ok: bool,
    pub diagnostics: Vec<Diagnostic>,
    pub receipt: Option<TrustReceipt>,
    pub verify_report: Option<VerifyReport>,
}

impl FullCheckOutcome {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("ok".into(), JsonValue::Bool(self.ok));
        m.insert(
            "diagnostics".into(),
            JsonValue::Arr(self.diagnostics.iter().map(|d| d.to_json()).collect()),
        );
        if let Some(r) = &self.receipt {
            m.insert("trust_receipt".into(), r.to_json());
        }
        if let Some(v) = &self.verify_report {
            m.insert(
                "bce_lines".into(),
                JsonValue::Arr(v.bce_sites.iter().map(|s| s.to_json()).collect()),
            );
        }
        JsonValue::Obj(m)
    }
}

/// Recursively load an Aegis entry file and inline all `import "path.ag";` modules
/// relative to each importing file's directory, with cycle detection.
pub fn load_program_with_imports(entry_path: &Path) -> Result<(Program, String), Diagnostic> {
    let mut visited = BTreeSet::new();
    let mut all_items = Vec::new();
    let mut combined_src = String::new();
    load_module_recursive(entry_path, &mut visited, &mut all_items, &mut combined_src)?;
    Ok((Program { items: all_items }, combined_src))
}

fn load_module_recursive(
    path: &Path,
    visited: &mut BTreeSet<PathBuf>,
    out_items: &mut Vec<Item>,
    combined_src: &mut String,
) -> Result<(), Diagnostic> {
    let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    if !visited.insert(canon.clone()) {
        return Ok(());
    }
    let src = fs::read_to_string(path).map_err(|e| {
        Diagnostic::error(
            "E_IMPORT_IO",
            "loader",
            Span::new(1, 1, 0, 0),
            format!("failed to read module '{}': {}", path.display(), e),
        )
    })?;
    combined_src.push_str(&format!("// module: {}\n{}\n", path.display(), src));
    let prog = parse_program(&src)?;
    let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
    for item in prog.items {
        if let Item::Import {
            path: rel,
            span,
        } = item
        {
            let mut target = base_dir.join(&rel);
            if !target.exists() && target.extension().is_none() {
                target.set_extension("ag");
            }
            if !target.exists() {
                return Err(Diagnostic::error(
                    "E_IMPORT_NOT_FOUND",
                    "loader",
                    span,
                    format!("imported module '{}' not found (resolved to '{}')", rel, target.display()),
                ));
            }
            load_module_recursive(&target, visited, out_items, combined_src)?;
        } else {
            out_items.push(item);
        }
    }
    Ok(())
}

pub fn run_check_program(
    prog: &Program,
    src_for_hash: &str,
    spec_prog: Option<&Program>,
    spec_src_for_hash: Option<&str>,
    impl_only: bool,
) -> FullCheckOutcome {
    run_check_program_with_solver(
        prog,
        src_for_hash,
        spec_prog,
        spec_src_for_hash,
        impl_only,
        SolverMode::Builtin,
    )
}

pub fn run_check_program_with_solver(
    prog: &Program,
    src_for_hash: &str,
    spec_prog: Option<&Program>,
    spec_src_for_hash: Option<&str>,
    impl_only: bool,
    solver: SolverMode,
) -> FullCheckOutcome {
    let mut all_diags = Vec::new();
    if let Some(sp) = spec_prog {
        all_diags.extend(enforce_spec_lock(prog, sp, impl_only));
    }

    let merged = merge_specs_into_program(prog, spec_prog);
    let l0_l1 = check_l0_l1(&merged);
    all_diags.extend(l0_l1.diagnostics.clone());

    let vrep = verify_l2_l3_with_solver(&merged, &l0_l1, solver);
    all_diags.extend(vrep.diagnostics.clone());

    let has_errors = all_diags.iter().any(|d| d.severity == Severity::Error);
    let emitted = emit_rust(&merged, &vrep);
    let lowering_ok = validate_lowering(&emitted, &vrep).is_ok();

    let mut caps = BTreeSet::new();
    for effs in l0_l1.fn_effects.values() {
        caps.extend(effs.iter().cloned());
    }
    let extern_seams: Vec<String> = l0_l1
        .extern_seams
        .iter()
        .map(|s| format!("extern \"{}\" fn {}", s.abi, s.name))
        .collect();
    let models_proved: Vec<String> = l0_l1
        .model_reports
        .iter()
        .filter(|m| m.proved)
        .map(|m| format!("{} ({} states)", m.name, m.states_explored))
        .collect();

    let retained_bounds = vrep.bce_sites.iter().filter(|s| !s.elided).count();
    let receipt = TrustReceipt {
        program_hash: sha256_hex(src_for_hash.as_bytes()),
        spec_hash: spec_src_for_hash.map(|s| sha256_hex(s.as_bytes())),
        impl_only_locked: impl_only && spec_prog.is_some(),
        all_verified: !has_errors && lowering_ok,
        axioms_used: vrep.total_axioms,
        total_elided_bounds_checks: vrep.elided_bounds_sites.len(),
        retained_bounds_checks: retained_bounds,
        termination_proofs: vrep.termination_proofs,
        overflow_checks_proved: vrep.overflow_checks_proved,
        external_smt_discharges: vrep.external_smt_discharges,
        lowering_validated: lowering_ok,
        checkfree_functions: vrep.checkfree_functions.clone(),
        capabilities: caps,
        extern_seams,
        kernel_verdicts: vrep.kernel_verdicts.clone(),
        models_proved,
    };

    FullCheckOutcome {
        ok: !has_errors,
        diagnostics: all_diags,
        receipt: Some(receipt),
        verify_report: Some(vrep),
    }
}

pub fn run_check_source(
    src: &str,
    spec_src: Option<&str>,
    impl_only: bool,
) -> FullCheckOutcome {
    let prog = match parse_program(src) {
        Ok(p) => p,
        Err(d) => {
            return FullCheckOutcome {
                ok: false,
                diagnostics: vec![d],
                receipt: None,
                verify_report: None,
            }
        }
    };

    let spec_prog = match spec_src {
        Some(ss) => match parse_program(ss) {
            Ok(sp) => Some(sp),
            Err(d) => {
                return FullCheckOutcome {
                    ok: false,
                    diagnostics: vec![d],
                    receipt: None,
                    verify_report: None,
                }
            }
        },
        None => None,
    };

    run_check_program(&prog, src, spec_prog.as_ref(), spec_src, impl_only)
}

pub fn run_check_file(
    entry_path: &Path,
    spec_path: Option<&Path>,
    impl_only: bool,
    cache_path: Option<&Path>,
) -> FullCheckOutcome {
    let (prog, combined_src) = match load_program_with_imports(entry_path) {
        Ok(res) => res,
        Err(d) => {
            return FullCheckOutcome {
                ok: false,
                diagnostics: vec![d],
                receipt: None,
                verify_report: None,
            }
        }
    };
    let (spec_prog, spec_src) = match spec_path {
        Some(sp) => match load_program_with_imports(sp) {
            Ok((p, s)) => (Some(p), Some(s)),
            Err(d) => {
                return FullCheckOutcome {
                    ok: false,
                    diagnostics: vec![d],
                    receipt: None,
                    verify_report: None,
                }
            }
        },
        None => (None, None),
    };
    let outcome = run_check_program(
        &prog,
        &combined_src,
        spec_prog.as_ref(),
        spec_src.as_deref(),
        impl_only,
    );
    if outcome.ok {
        if let (Some(cp), Some(vrep)) = (cache_path, &outcome.verify_report) {
            let mut cache = ProofCache::load(cp);
            for (cert, verdict) in vrep.certificates.iter().zip(vrep.kernel_verdicts.iter()) {
                cache.store(&cert.semantic_hash, verdict);
            }
            let _ = cache.save(cp);
        }
    }
    outcome
}

pub fn run_check_source_with_solver(
    src: &str,
    spec_src: Option<&str>,
    impl_only: bool,
    solver: SolverMode,
) -> FullCheckOutcome {
    let prog = match parse_program(src) {
        Ok(p) => p,
        Err(d) => {
            return FullCheckOutcome {
                ok: false,
                diagnostics: vec![d],
                receipt: None,
                verify_report: None,
            }
        }
    };

    let spec_prog = match spec_src {
        Some(ss) => match parse_program(ss) {
            Ok(sp) => Some(sp),
            Err(d) => {
                return FullCheckOutcome {
                    ok: false,
                    diagnostics: vec![d],
                    receipt: None,
                    verify_report: None,
                }
            }
        },
        None => None,
    };

    run_check_program_with_solver(&prog, src, spec_prog.as_ref(), spec_src, impl_only, solver)
}

pub fn run_check_file_with_solver(
    entry_path: &Path,
    spec_path: Option<&Path>,
    impl_only: bool,
    cache_path: Option<&Path>,
    solver: SolverMode,
) -> FullCheckOutcome {
    let (prog, combined_src) = match load_program_with_imports(entry_path) {
        Ok(res) => res,
        Err(d) => {
            return FullCheckOutcome {
                ok: false,
                diagnostics: vec![d],
                receipt: None,
                verify_report: None,
            }
        }
    };
    let (spec_prog, spec_src) = match spec_path {
        Some(sp) => match load_program_with_imports(sp) {
            Ok((p, s)) => (Some(p), Some(s)),
            Err(d) => {
                return FullCheckOutcome {
                    ok: false,
                    diagnostics: vec![d],
                    receipt: None,
                    verify_report: None,
                }
            }
        },
        None => (None, None),
    };
    let outcome = run_check_program_with_solver(
        &prog,
        &combined_src,
        spec_prog.as_ref(),
        spec_src.as_deref(),
        impl_only,
        solver,
    );
    if outcome.ok {
        if let (Some(cp), Some(vrep)) = (cache_path, &outcome.verify_report) {
            let mut cache = ProofCache::load(cp);
            for (cert, verdict) in vrep.certificates.iter().zip(vrep.kernel_verdicts.iter()) {
                cache.store(&cert.semantic_hash, verdict);
            }
            let _ = cache.save(cp);
        }
    }
    outcome
}

pub fn run_proptest_source(
    src: &str,
    fn_filter: Option<&str>,
    cfg: &ProptestConfig,
) -> Result<Vec<ProptestResult>, String> {
    let prog = parse_program(src).map_err(|d| d.to_string())?;
    run_proptests(&prog, fn_filter, cfg)
}

pub fn run_audit_source(src: &str) -> Result<(Vec<SpecAuditResult>, Vec<Diagnostic>), Diagnostic> {
    let prog = parse_program(src)?;
    Ok(audit_specs(&prog))
}

pub fn run_context_source(src: &str, fn_name: &str) -> Result<ContextSlice, String> {
    let prog = parse_program(src).map_err(|d| d.to_string())?;
    build_context_slice(&prog, src, fn_name)
}

pub fn run_sim_source(src: &str, fn_name: &str, cfg: &SimConfig) -> Result<SimOutcome, String> {
    let prog = parse_program(src).map_err(|d| d.to_string())?;
    run_simulation(&prog, fn_name, cfg)
}

pub fn run_synth_invariants_source(
    src: &str,
) -> Result<Vec<(String, usize, String)>, Diagnostic> {
    let prog = parse_program(src)?;
    Ok(synthesize_invariants_for_program(&prog))
}

pub fn run_build_source(
    src: &str,
    spec_src: Option<&str>,
    impl_only: bool,
) -> Result<(String, TrustReceipt, BTreeMap<String, String>), FullCheckOutcome> {
    let outcome = run_check_source(src, spec_src, impl_only);
    if !outcome.ok {
        return Err(outcome);
    }
    let prog = parse_program(src).unwrap();
    let spec_prog = spec_src.map(|s| parse_program(s).unwrap());
    let merged = merge_specs_into_program(&prog, spec_prog.as_ref());
    let vrep = outcome.verify_report.unwrap();
    let rust_code = emit_rust(&merged, &vrep);
    let receipt = outcome.receipt.unwrap();
    Ok((rust_code, receipt, vrep.smt2_obligations))
}

pub fn run_build_file(
    entry_path: &Path,
    spec_path: Option<&Path>,
    impl_only: bool,
    cache_path: Option<&Path>,
) -> Result<(String, TrustReceipt, BTreeMap<String, String>), FullCheckOutcome> {
    let (prog, combined_src) = load_program_with_imports(entry_path).map_err(|d| FullCheckOutcome {
        ok: false,
        diagnostics: vec![d],
        receipt: None,
        verify_report: None,
    })?;
    let (spec_prog, spec_src) = match spec_path {
        Some(sp) => {
            let (p, s) = load_program_with_imports(sp).map_err(|d| FullCheckOutcome {
                ok: false,
                diagnostics: vec![d],
                receipt: None,
                verify_report: None,
            })?;
            (Some(p), Some(s))
        }
        None => (None, None),
    };
    let outcome = run_check_program(
        &prog,
        &combined_src,
        spec_prog.as_ref(),
        spec_src.as_deref(),
        impl_only,
    );
    if !outcome.ok {
        return Err(outcome);
    }
    if let (Some(cp), Some(vrep)) = (cache_path, &outcome.verify_report) {
        let mut cache = ProofCache::load(cp);
        for (cert, verdict) in vrep.certificates.iter().zip(vrep.kernel_verdicts.iter()) {
            cache.store(&cert.semantic_hash, verdict);
        }
        let _ = cache.save(cp);
    }
    let merged = merge_specs_into_program(&prog, spec_prog.as_ref());
    let vrep = outcome.verify_report.unwrap();
    let rust_code = emit_rust(&merged, &vrep);
    let receipt = outcome.receipt.unwrap();
    Ok((rust_code, receipt, vrep.smt2_obligations))
}
