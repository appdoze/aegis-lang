pub mod ast;
pub mod auditor;
pub mod checker;
pub mod codegen;
pub mod context;
pub mod hash;
pub mod kernel;
pub mod lexer;
pub mod mcp;
pub mod parser;
pub mod sim;
pub mod span;
pub mod verifier;

use crate::auditor::{audit_specs, SpecAuditResult};
use crate::checker::check_l0_l1;
use crate::codegen::emit_rust;
use crate::context::{build_context_slice, ContextSlice};
use crate::hash::sha256_hex;
use crate::kernel::TrustReceipt;
use crate::parser::parse_program;
use crate::sim::{run_simulation, SimConfig, SimOutcome};
use crate::span::{Diagnostic, JsonValue, Severity};
use crate::verifier::{enforce_spec_lock, merge_specs_into_program, verify_l2_l3, VerifyReport};
use std::collections::{BTreeMap, BTreeSet};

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

    let mut all_diags = Vec::new();
    if let Some(ref sp) = spec_prog {
        all_diags.extend(enforce_spec_lock(&prog, sp, impl_only));
    }

    let merged = merge_specs_into_program(&prog, spec_prog.as_ref());
    let l0_l1 = check_l0_l1(&merged);
    all_diags.extend(l0_l1.diagnostics.clone());

    let vrep = verify_l2_l3(&merged, &l0_l1);
    all_diags.extend(vrep.diagnostics.clone());

    let has_errors = all_diags.iter().any(|d| d.severity == Severity::Error);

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
        program_hash: sha256_hex(src.as_bytes()),
        spec_hash: spec_src.map(|s| sha256_hex(s.as_bytes())),
        impl_only_locked: impl_only && spec_src.is_some(),
        all_verified: !has_errors,
        axioms_used: vrep.total_axioms,
        total_elided_bounds_checks: vrep.elided_bounds_sites.len(),
        retained_bounds_checks: retained_bounds,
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
