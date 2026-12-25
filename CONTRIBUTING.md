# Contributing to Aegis

Contributions—from both humans and AI coding agents—are welcome!

## Principles
1. **Minimal Trusted Computing Base (TCB):** Keep zero external crate dependencies in `Cargo.toml` and keep `src/kernel.rs` tiny and independently auditable.
2. **Deterministic Everything:** All diagnostics, hashes, simulation traces, and `trust.json` receipts must be deterministic across platforms (prefer `BTreeMap`/`BTreeSet`).
3. **Every Feature Needs a Test:** Add integration tests in `tests/integration_tests.rs` covering both the passing path and the exact error diagnostic code (`E_*`) on failure.

## Local Verification
```bash
cargo test
cargo run --quiet -- check examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only
cargo run --quiet -- audit-spec examples/weak_spec.ag
cargo run --quiet -- sim examples/consensus_sim.ag --fn run_round --seeds 25 --fault-drop 0.25
cargo run --quiet -- build examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only --out target/aegis_out --emit-smt
rustc --crate-type lib target/aegis_out/generated.rs -o target/aegis_out/libaegis_gen.rlib
```
