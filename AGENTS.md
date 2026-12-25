# AGENTS.md — AI Coding Agent Instructions for Aegis

This repository implements the **Aegis** AI-native verified systems programming language (`cargo test`, zero external dependencies).

## Core Invariants for Agents Working on This Repo
1. **Keep the Trusted Computing Base (TCB) tiny and dependency-free:**
   - Do **not** add external crates to `Cargo.toml` unless explicitly requested. Aegis must bootstrap offline with `rustc` + `cargo` in seconds.
   - Keep `src/kernel.rs` small, pure, and independently auditable; it must never depend on `verifier.rs` internals.
2. **Never weaken specs or bypass `--impl-only` checks:**
   - When modifying examples or adding new `.ag` implementations paired with `.spec.ag`, always verify with `--impl-only` and `audit-spec`.
3. **Preserve deterministic JSON & SHA-256 outputs:**
   - Use `BTreeMap` / `BTreeSet` (never `HashMap` / `HashSet`) for any serialized AST, diagnostic, hash, or `trust.json` field so outputs are 100% deterministic across runs and platforms.

## Verification Checklist Before Finishing Any Change
```bash
cargo test
cargo run --quiet -- check examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only
cargo run --quiet -- audit-spec examples/weak_spec.ag
cargo run --quiet -- build examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only --out target/aegis_out --emit-smt
rustc --crate-type lib target/aegis_out/generated.rs -o target/aegis_out/libaegis_gen.rlib
```
