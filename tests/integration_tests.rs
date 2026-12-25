use aegis::mcp::handle_mcp_request;
use aegis::sim::SimConfig;
use aegis::span::JsonValue;
use aegis::{
    run_audit_source, run_build_source, run_check_source, run_context_source, run_sim_source,
};

#[test]
fn test_full_showcase_passes_with_spec_lock_and_kernel() {
    let src = include_str!("../examples/safe_math.ag");
    let spec = include_str!("../examples/safe_math.spec.ag");
    let outcome = run_check_source(src, Some(spec), true);
    assert!(
        outcome.ok,
        "expected clean verification, got diagnostics: {:?}",
        outcome.diagnostics
    );
    let receipt = outcome.receipt.expect("trust receipt");
    assert!(receipt.all_verified);
    assert!(receipt.impl_only_locked);
    assert_eq!(receipt.axioms_used, 0);
    assert_eq!(receipt.total_elided_bounds_checks, 1);
    assert_eq!(receipt.models_proved.len(), 1);
    assert!(receipt.models_proved[0].starts_with("Airlock"));
    assert_eq!(receipt.extern_seams.len(), 1);
    assert!(receipt.kernel_verdicts.iter().all(|v| v.valid));
}

#[test]
fn test_l0_origin_inference_rejects_move_while_viewed_and_dangling_view() {
    let bad_move = r#"
fn longer(x: str, y: str) -> view str {
    if len(x) >= len(y) { return view x } else { return view y }
}
fn caller() -> i64 {
    let name = "orbit"
    let best = longer(name, "sun")
    let gone = move name
    return len(best)
}
"#;
    let out = run_check_source(bad_move, None, false);
    assert!(!out.ok);
    assert!(
        out.diagnostics.iter().any(|d| d.code == "E_MOVE_WHILE_VIEWED"),
        "expected E_MOVE_WHILE_VIEWED, got {:?}",
        out.diagnostics
    );

    let bad_dangle = r#"
fn dangling() -> view str {
    let local = "temp"
    return view local
}
"#;
    let out2 = run_check_source(bad_dangle, None, false);
    assert!(!out2.ok);
    assert!(
        out2.diagnostics.iter().any(|d| d.code == "E_DANGLING_VIEW"),
        "expected E_DANGLING_VIEW, got {:?}",
        out2.diagnostics
    );
}

#[test]
fn test_l0_typed_effects_catches_undeclared_direct_and_transitive() {
    let bad_eff = r#"
fn send_ping() -> bool needs { Net } {
    return Net.send(1, 99)
}
fn pure_fn() -> bool {
    return send_ping()
}
"#;
    let out = run_check_source(bad_eff, None, false);
    assert!(!out.ok);
    assert!(
        out.diagnostics.iter().any(|d| d.code == "E_EFFECT_VIOLATION"),
        "expected E_EFFECT_VIOLATION, got {:?}",
        out.diagnostics
    );
}

#[test]
fn test_l1_refinement_and_buggy_model_checker_shortest_trace() {
    let bad_ref = r#"
type Month = i64 where self >= 1 && self <= 12
fn f(m: Month) -> i64 { return m }
fn main() -> i64 { return f(13) }
"#;
    let out = run_check_source(bad_ref, None, false);
    assert!(!out.ok);
    assert!(out.diagnostics.iter().any(|d| d.code == "E_REFINEMENT_VIOLATION"));

    let buggy_airlock = r#"
model BrokenAirlock {
    state {
        inner: bool = false,
        outer: bool = false,
    }
    action open_inner { inner = true }
    action open_outer { outer = true }
    invariant { !(inner && outer) }
}
"#;
    let out2 = run_check_source(buggy_airlock, None, false);
    assert!(!out2.ok);
    let diag = out2
        .diagnostics
        .iter()
        .find(|d| d.code == "E_MODEL_INVARIANT")
        .expect("model invariant violation");
    let ce = diag.counterexample.as_ref().expect("trace counterexample");
    assert!(ce.get("trace").unwrap().contains("->"));
}

#[test]
fn test_l2_contract_failure_produces_minimal_counterexample_and_bounds_check() {
    let buggy_clamp = r#"
#[contract]
fn bad_clamp(x: i64, lo: i64, hi: i64) -> i64
    requires { lo <= hi }
    ensures  { result >= lo && result <= hi }
{
    if x < lo { return lo }
    return x
}
"#;
    let out = run_check_source(buggy_clamp, None, false);
    assert!(!out.ok);
    let diag = out
        .diagnostics
        .iter()
        .find(|d| d.code == "E_POSTCONDITION_FAILED")
        .expect("postcondition error");
    assert!(
        diag.counterexample.is_some(),
        "expected concrete counterexample on failed contract"
    );

    let unchecked_idx = r#"
#[contract]
fn unsafe_at(buf: [i64], idx: i64) -> i64 {
    return buf[idx]
}
"#;
    let out2 = run_check_source(unchecked_idx, None, false);
    assert!(!out2.ok);
    assert!(out2.diagnostics.iter().any(|d| d.code == "E_BOUNDS_UNPROVEN"));
}

#[test]
fn test_anti_gaming_spec_lock_blocks_tampering_and_axioms() {
    let spec = r#"
#[verified]
spec fn inc(x: i64) -> i64
    requires { x >= 0 }
    ensures  { result == x + 1 }
"#;
    let cheated_impl = r#"
#[verified]
fn inc(x: i64) -> i64
    requires { x >= 0 }
    ensures  { true }
{
    assume x > 100
    return 0
}
"#;
    let out = run_check_source(cheated_impl, Some(spec), true);
    assert!(!out.ok);
    assert!(out
        .diagnostics
        .iter()
        .any(|d| d.code == "E_SPEC_CONTRACT_TAMPERED"));
    assert!(out.diagnostics.iter().any(|d| d.code == "E_AXIOM_FORBIDDEN"));
}

#[test]
fn test_spec_mutation_auditor_flags_weak_spec_and_approves_strong_spec() {
    let src = include_str!("../examples/weak_spec.ag");
    let (results, diags) = run_audit_source(src).expect("audit");
    let weak = results.iter().find(|r| r.fn_name == "weak_abs").unwrap();
    let strong = results.iter().find(|r| r.fn_name == "strong_max").unwrap();

    assert!(
        !weak.surviving_mutants.is_empty(),
        "weak_abs should allow trivial constant_return(0) mutant"
    );
    assert!(diags.iter().any(|d| d.code == "E_SPEC_TOO_WEAK"));
    assert_eq!(
        strong.surviving_mutants.len(),
        0,
        "strong_max should kill all adversarial mutants, survived: {:?}",
        strong.surviving_mutants
    );
}

#[test]
fn test_deterministic_simulation_and_reproducible_fault_seed() {
    let src = include_str!("../examples/consensus_sim.ag");
    let cfg = SimConfig {
        seeds: 20,
        start_seed: 0xAE61_5000,
        fault_drop_rate: 0.35,
        clock_skew_max: 10,
        max_steps: 2000,
    };
    let ok_res = run_sim_source(src, "run_round", &cfg).expect("sim ok");
    assert!(ok_res.passed);

    let fail_res = run_sim_source(src, "fragile_round", &cfg).expect("sim fail");
    assert!(!fail_res.passed);
    let seed = fail_res.failing_seed.expect("failing seed");

    // Replaying exact failing seed must reproduce deterministically
    let replay_cfg = SimConfig {
        seeds: 1,
        start_seed: seed,
        fault_drop_rate: 0.35,
        clock_skew_max: 10,
        max_steps: 2000,
    };
    let replay = run_sim_source(src, "fragile_round", &replay_cfg).expect("replay");
    assert!(!replay.passed);
    assert_eq!(replay.failing_seed, Some(seed));
    assert_eq!(replay.trace, fail_res.trace);
}

#[test]
fn test_context_slicer_reduces_tokens_and_codegen_emits_elided_bounds() {
    let src = include_str!("../examples/safe_math.ag");
    let slice = run_context_source(src, "clamp").expect("slice");
    assert!(slice.reduction_pct > 50.0);
    assert!(slice.slice_text.contains("fn clamp"));
    assert!(!slice.slice_text.contains("Airlock"));

    let spec = include_str!("../examples/safe_math.spec.ag");
    let (rust_code, receipt, smt2) = run_build_source(src, Some(spec), true).expect("build");
    assert!(rust_code.contains("/* AEGIS PROVEN IN-BOUNDS */"));
    assert!(rust_code.contains("pub fn longer<'a>"));
    assert!(smt2.contains_key("clamp"));
    assert_eq!(receipt.total_elided_bounds_checks, 1);
}

#[test]
fn test_mcp_oracle_json_rpc_roundtrip() {
    let init = handle_mcp_request(r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#);
    assert!(init.to_string_compact().contains("aegis-oracle"));

    let list = handle_mcp_request(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    assert!(list.to_string_compact().contains("aegis_check"));
    assert!(list.to_string_compact().contains("aegis_audit_spec"));

    let call = handle_mcp_request(
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"aegis_check","arguments":{"source":"fn ok(x: i64) -> i64 requires { x >= 0 } ensures { result >= 0 } { return x }"}}}"#,
    );
    let compact = call.to_string_compact();
    assert!(compact.contains("\"ok\": true") || compact.contains("\\\"ok\\\": true"));
    if let JsonValue::Obj(m) = call {
        assert!(m.contains_key("result"));
    }
}

#[test]
fn test_checkfree_passes_when_elided_and_rejects_retained_bounds() {
    let src = include_str!("../examples/goose_fusion.ag");
    let out = run_check_source(src, None, false);
    assert!(
        out.ok,
        "goose_fusion.ag should pass check, got: {:?}",
        out.diagnostics
    );
    let receipt = out.receipt.expect("receipt");
    assert!(receipt.checkfree_functions.contains(&"fast_sum_pair".to_string()));
    assert_eq!(receipt.total_elided_bounds_checks, 2);
    assert_eq!(receipt.retained_bounds_checks, 1); // dynamic_lookup

    let vrep = out.verify_report.expect("vrep");
    assert!(vrep.bce_sites.iter().any(|s| s.fn_name == "fast_sum_pair" && s.elided));
    assert!(vrep.bce_sites.iter().any(|s| s.fn_name == "dynamic_lookup" && !s.elided));

    // A #[checkfree] function with an unproven index MUST hard-fail with E_CHECKFREE_VIOLATION
    let bad_checkfree = r#"
#[checkfree]
fn broken_hot_loop(buf: [i64], idx: i64) -> i64 {
    return buf[idx]
}
"#;
    let out2 = run_check_source(bad_checkfree, None, false);
    assert!(!out2.ok);
    assert!(
        out2.diagnostics.iter().any(|d| d.code == "E_CHECKFREE_VIOLATION"),
        "expected E_CHECKFREE_VIOLATION, got {:?}",
        out2.diagnostics
    );
}

#[test]
fn test_arena_scoped_ok_and_rejects_view_escape() {
    let escaping_assign = r#"
fn bad_arena_escape() -> i64 {
    let mut leaked = view "init"
    arena scratch {
        let local_str = "arena_only"
        leaked = view local_str
    }
    return len(leaked)
}
"#;
    let out = run_check_source(escaping_assign, None, false);
    assert!(!out.ok);
    assert!(
        out.diagnostics.iter().any(|d| d.code == "E_ARENA_ESCAPE"),
        "expected E_ARENA_ESCAPE, got {:?}",
        out.diagnostics
    );

    let escaping_return = r#"
fn bad_arena_return() -> view str {
    arena scratch {
        let s = "ephemeral"
        return view s
    }
}
"#;
    let out2 = run_check_source(escaping_return, None, false);
    assert!(!out2.ok);
    assert!(
        out2.diagnostics.iter().any(|d| d.code == "E_ARENA_ESCAPE"),
        "expected E_ARENA_ESCAPE on return, got {:?}",
        out2.diagnostics
    );
}

#[test]
fn test_isolated_worker_rejects_shared_view_and_contains_faults_in_sim() {
    // Static L0 isolation: passing a borrowed `view` into Worker.spawn_contained is forbidden
    let bad_shared = r#"
fn worker(s: str) -> i64 { return len(s) }
fn bad_spawn() -> bool needs { Worker } {
    let msg = "shared"
    let v = view msg
    return Worker.spawn_contained(worker, v)
}
"#;
    let out = run_check_source(bad_shared, None, false);
    assert!(!out.ok);
    assert!(
        out.diagnostics.iter().any(|d| d.code == "E_WORKER_SHARED_STATE"),
        "expected E_WORKER_SHARED_STATE, got {:?}",
        out.diagnostics
    );

    // Deterministic simulation: attempt 0 fails inside worker (contained), attempt 1 succeeds!
    let src = include_str!("../examples/goose_fusion.ag");
    let cfg = SimConfig {
        seeds: 5,
        start_seed: 0xAE61_5000,
        fault_drop_rate: 0.0,
        clock_skew_max: 0,
        max_steps: 2000,
    };
    let sim_res = run_sim_source(src, "supervise_workers", &cfg).expect("sim");
    assert!(sim_res.passed, "supervisor should recover cleanly: {:?}", sim_res);
    assert_eq!(sim_res.final_return.as_deref(), Some("2"));
    assert!(sim_res.trace.iter().any(|t| t.contains("CONTAINED_FAIL")));
    assert!(sim_res.trace.iter().any(|t| t.contains("-> OK")));

    // Codegen lowers arena and contained workers to clean Rust
    let (rust_code, _, _) = run_build_source(src, None, false).expect("build goose_fusion");
    assert!(rust_code.contains("#[checkfree] GUARANTEED ZERO RUNTIME BOUNDS CHECKS"));
    assert!(rust_code.contains("Aegis O(1) scoped data-stack arena (scratch)"));
    assert!(rust_code.contains("std::panic::catch_unwind"));
}

#[test]
fn test_loop_invariant_proves_checkfree_bounds_and_rejects_off_by_one() {
    let valid_loop = r#"
#[checkfree]
#[verified]
fn sum_all(buf: [i64]) -> i64 {
    let n = len(buf)
    let mut i = 0
    let mut acc = 0
    while i < n invariant { i >= 0 && i <= n } {
        acc = acc + buf[i]
        i = i + 1
    }
    return acc
}
"#;
    let out = run_check_source(valid_loop, None, false);
    assert!(out.ok, "valid loop should pass: {:?}", out.diagnostics);
    let r = out.receipt.unwrap();
    assert_eq!(r.total_elided_bounds_checks, 1);
    assert_eq!(r.retained_bounds_checks, 0);

    // Off-by-one loop `i <= n` MUST fail #[checkfree] because `buf[n]` is out of bounds!
    let off_by_one = r#"
#[checkfree]
fn buggy_sum(buf: [i64]) -> i64 {
    let n = len(buf)
    let mut i = 0
    let mut acc = 0
    while i <= n invariant { i >= 0 && i <= n } {
        acc = acc + buf[i]
        i = i + 1
    }
    return acc
}
"#;
    let out2 = run_check_source(off_by_one, None, false);
    assert!(!out2.ok);
    assert!(
        out2.diagnostics.iter().any(|d| d.code == "E_CHECKFREE_VIOLATION"),
        "expected E_CHECKFREE_VIOLATION for off-by-one loop, got {:?}",
        out2.diagnostics
    );

    // Broken inductive step (invariant claims i <= n - 1, but loop runs while i < n and increments i to n!)
    let bad_inductive = r#"
#[verified]
fn bad_inv(buf: [i64]) -> i64 {
    let n = len(buf)
    let mut i = 0
    while i < n invariant { i >= 0 && i < n } {
        i = i + 1
    }
    return i
}
"#;
    let out3 = run_check_source(bad_inductive, None, false);
    assert!(!out3.ok);
    assert!(
        out3.diagnostics.iter().any(|d| d.code == "E_LOOP_INVARIANT_FAILED"),
        "expected E_LOOP_INVARIANT_FAILED, got {:?}",
        out3.diagnostics
    );
}

#[test]
fn test_div_by_zero_rejected_and_proven_when_guarded() {
    let bad_div = r#"
#[checkfree]
fn unsafe_div(a: i64, b: i64) -> i64 {
    return a / b
}
"#;
    let out = run_check_source(bad_div, None, false);
    assert!(!out.ok);
    assert!(out.diagnostics.iter().any(|d| d.code == "E_CHECKFREE_VIOLATION"));

    let safe_div = r#"
#[checkfree]
fn safe_div(a: i64, b: i64) -> i64
    requires { b > 0 }
{
    return a / b
}
"#;
    let out2 = run_check_source(safe_div, None, false);
    assert!(out2.ok, "guarded div should pass: {:?}", out2.diagnostics);
}

#[test]
fn test_aegis_stream_app_full_verification_spec_lock_and_sim() {
    let src = include_str!("../apps/aegis_stream/stream_core.ag");
    let spec = include_str!("../apps/aegis_stream/stream_core.spec.ag");

    let out = run_check_source(src, Some(spec), true);
    assert!(
        out.ok,
        "AegisStream app failed verification: {:?}",
        out.diagnostics
    );
    let receipt = out.receipt.expect("receipt");
    assert!(receipt.all_verified);
    assert!(receipt.impl_only_locked);
    assert_eq!(receipt.axioms_used, 0);
    assert_eq!(receipt.retained_bounds_checks, 0);
    assert_eq!(receipt.total_elided_bounds_checks, 9); // 2 + 4 + 2 + 1 bounds checks elided!
    assert_eq!(receipt.checkfree_functions.len(), 4);
    assert_eq!(receipt.models_proved.len(), 1);
    assert!(receipt.models_proved[0].starts_with("CircuitBreaker"));

    // Run deterministic simulation with 30% packet drops and verify resilient ingest recovers
    let cfg = SimConfig {
        seeds: 30,
        start_seed: 0xAE61_5000,
        fault_drop_rate: 0.30,
        clock_skew_max: 15,
        max_steps: 5000,
    };
    let sim = run_sim_source(src, "run_resilient_ingest", &cfg).expect("sim");
    assert!(sim.passed, "resilient ingest failed sim: {:?}", sim);
}
