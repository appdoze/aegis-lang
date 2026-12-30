# Aegis Limitations & Honest Trust Boundaries

> **Status Warning:** Aegis (`v0.4.0`) is an **early research prototype**, not a production programming language. Do **not** ship security-critical, cryptographic, or untrusted-input production systems on it yet.

Like Rattle's candid Threat Model and Goose's Limitations section, this document records every real constraint, unverified boundary, and performance caveat observed in Aegis today (and notes which earlier limits were fixed in `v0.4.0`).

---

## 1. Language & Type-System Limitations

- **Generics & type inference (`v0.4.0` upgraded):** Aegis now natively enforces trait implementation completeness (`E_TRAIT_MISSING_METHOD`, `E_TRAIT_SIG_MISMATCH`, `E_UNKNOWN_TRAIT`), function call arity (`E_CALL_ARITY`), and duplicate definitions (`E_DUPLICATE_DEF`) before `rustc` ever runs. Full Hindley-Milner generic type-parameter inference and associated types are still delegated to `rustc` on lowered output.
- **No closures or `async`/`await`:** Concurrency is modeled via typed effects (`needs { Worker, Net, Clock, Rng }`), isolated `Worker.spawn_contained(...)`, and deterministic `Worker.race(a, b)`.
- **Local manifest & Cargo seams (`v0.4.0` upgraded):** `aegis.toml` manifests (`--manifest`) now configure entry/spec/solver settings and auto-generate companion `Cargo.toml` files for `[rust_deps]`, though Aegis does not yet host its own central package registry.

---

## 2. Verification & Solver Limitations

- **Offline kernel + pluggable external SMT (`v0.4.0` upgraded):** The zero-dependency kernel (`src/kernel.rs`) now supports difference logic (`u - v <= c` including two-variable differences for termination measures), multi-variable interval arithmetic, `#[checked_overflow]` bounds proofs, loop termination (`decreases { expr }`), first-order universal quantifiers (`forall (i in lo..hi) { ... }`), known-bits `QF_BV` bounds, and exact 1–3 variable Linear-MBA equivalence. For nonlinear polynomials or >3-variable formulas, `--solver auto|z3|cvc5` dispatches to external `z3`/`cvc5` if installed on `PATH` (and `aegis proptest` fuzzes & delta-shrinks nonlinear contracts when no external solver is installed).
- **Still not natively verified offline:** General heap/pointer separation logic and complex multi-pointer non-monotonic loop-invariant synthesis still require explicit invariants or external SMT.
- **Bounded model checking:** Built-in BFS model checking (`model { ... }`) caps exploration at `4,096` states—ideal for small protocol state machines (`Airlock`, `CircuitBreaker`), not huge unbounded state spaces.
- **Mutation auditor (`v0.4.0` upgraded):** `aegis audit-spec` now performs deep AST mutations (flipping `<`/`<=`/`>`/`>=`/`==`/`!=`/`+`/`-`/`*`/`&&`/`||`) on top of constant/passthrough/branch-swap/off-by-one mutants. Passing 100% of mutants is strong evidence against hollow contracts, *not* a mathematical proof of specification completeness.

---

## 3. Trusted Computing Base (TCB) & Security Boundaries

Even when `trust.json` reports `all_verified: true`, `lowering_validated: true`, and `axioms_used: 0`, the following components remain **trusted (unverified)**:

1. **The frontend & symbolic executor (`lexer.rs`, `parser.rs`, `checker.rs`, `verifier.rs`):** While `src/kernel.rs` independently re-checks emitted proof certificates, it trusts that symbolic obligations accurately reflect parsed source semantics.
2. **Lowering & native compiler (`codegen.rs`, `rustc`, LLVM):** `v0.4.0` adds an independent CSIR-to-Rust lowering validator (`validate_lowering`, recorded as `lowering_validated: true` in `trust.json`) confirming every emitted `unsafe` block strictly corresponds to an Aegis-certified proven-bounds site. However, full machine-code equivalence of `rustc`/LLVM remains outside the proof boundary.
3. **Human/Auditor Specifications (`.spec.ag`):** A formal proof only proves the code matches the spec—if the spec itself misunderstands business intent, the bug will be faithfully proved.
4. **FFI Seams (`extern "rust"`):** External crates/functions are opaque to the verifier. Aegis tracks them transparently in `trust.json`'s `extern_seams` list, but does not verify their internals.
5. **Stack/OOM limits & opt-in overflow checking:** `#[checked_overflow]` now proves integer arithmetic stays within `i64` bounds (exempting explicit `+%`/`-%`/`*%`), and `decreases` proves loop termination—however functions without `#[checked_overflow]` or `decreases` do not automatically prove overflow-freedom or termination, and OS stack/heap exhaustion remains outside the proof model.
6. **Effect lowering coverage (`v0.4.0` upgraded):** `v0.4.0` wires real Rust `std` OS handlers for `Clock`, `Fs`, `Rng`, `Worker`, `Net` (`std::net`), and `Proc` (`std::process::Command`); database (`Sql`) effects still require host `extern "rust"` bindings.

---

## 4. Honest Performance Realities (Measured on `AegisStream`)

Benchmarked on **20,000,000 `i64` samples (~152 MB)** with `rustc -C opt-level=3 -C target-cpu=native` comparing Aegis-compiled [stream_core.ag](../apps/aegis_stream/stream_core.ag) against idiomatic Safe Rust ([bench_harness.rs](../apps/aegis_stream/bench_harness.rs)), 3 independent runs (median of 7 warmed iterations):

| Kernel | Safe Rust | **Aegis** | Speedup | Takeaway |
| :--- | :--- | :--- | :--- | :--- |
| `symmetric_pair_diff` *(2-pointer `lo_i`/`hi_i`)* | `11.8 – 13.3 ms` | **`8.2 – 9.1 ms`** | **1.44× – 1.52×** | **Real speedup:** LLVM cannot eliminate Safe Rust's converging 2-pointer bounds checks; Aegis proves & elides both. |
| `rolling_window4_checksum` *(4-tap `i..i+3`)* | `13.7 – 18.7 ms` | **`13.9 – 14.7 ms`** | **0.98× – 1.27×** | **Modest win / tie:** Sensitive to LLVM SCEV index lowering (early prototype was `0.84×` until `(i as usize) + k` lowering was added). |
| `scan_spike_count` *(2-idx delta)* | `12.2 – 14.0 ms` | **`13.0 – 14.3 ms`** | **0.85× – 1.07×** | **Tie:** Branch/memory-bandwidth bound. |
| `clamped_sum` *(1-idx loop + `arena`)* | `9.3 – 12.7 ms` | **`9.7 – 12.8 ms`** | **0.92× – 1.00×** | **Tie:** LLVM already auto-eliminates simple `0..n` bounds checks in Safe Rust. |

**Key lesson:** Aegis does **not** magically beat LLVM on trivial loops where Rust already eliminates bounds checks. Its real runtime speed wins appear on **multi-index stencils, converging pointers, and complex invariants** where Safe Rust retains runtime checks—and its biggest overall advantage is **preventing bugs, weak specs, and AI reward hacking without writing `unsafe` or `'a` lifetimes**.
