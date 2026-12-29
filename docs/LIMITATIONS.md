# Aegis Limitations & Honest Trust Boundaries

> **Status Warning:** Aegis (`v0.3.0`) is an **early research prototype**, not a production programming language. Do **not** ship security-critical, cryptographic, or untrusted-input production systems on it yet.

Like Rattle's candid Threat Model and Goose's Limitations section, this document records every real constraint, unverified boundary, and performance caveat observed in Aegis today.

---

## 1. Language & Type-System Limitations

- **Basic generics & trait checking:** `v0.3.0` parses and lowers generic `<T, U>` structs/functions, `trait` definitions, `impl` blocks, `enum` / `#[packed_enum]` with exhaustive `match`, `mut [T]` slices, bit-exact endian types, and `import "mod.ag"` multi-file loading—however full trait-bound resolution, associated types, and whole-program type inference are still simplified (Rust's `rustc` performs final monomorphization type-checking on lowered output).
- **No closures, function pointers, or `async`/`await`:** Concurrency is modeled via typed effects (`needs { Worker, Net, Clock, Rng }`) and isolated `Worker.spawn_contained(...)`.
- **No package registry / build graph yet:** Multi-file `import "mod.ag"` resolves local relative files recursively with cycle detection, but there is no external package manager yet.

---

## 2. Verification & Solver Limitations

- **Offline solver scope (`src/kernel.rs` + `src/verifier.rs`):** The zero-dependency kernel now combines Bellman-Ford difference logic (`u - v <= c`), multi-variable interval arithmetic, known-bits bitvector bounds (`x & mask`, `word[hi..lo]`, shifts), exact 1–3 variable Linear-MBA minterm equivalence over $\mathbb{Z}_{2^{64}}$, and Hoare-logic loop invariants (with automatic synthesis for standard counter/bounds loops). It **cannot** natively prove:
  - General arbitrary-degree nonlinear polynomial algebra or >3-variable MBA identities
  - Quantified array properties (`forall i. arr[i] <= arr[i + 1]`)
  - Complex heap / pointer aliasing or separation logic
  - *(Workaround today: `aegis build --emit-smt` exports standard `.smt2` obligations—including `bvand`/`bvxor`/`extract`—for external Z3/CVC5 cross-checking.)*
- **Heuristic loop-invariant synthesis:** `aegis synth-invariant` automatically synthesizes standard counter/bounds invariants (`while i < n`), while complex multi-pointer or non-monotonic invariants still benefit from explicit `invariant { ... }` annotations.
- **Bounded model checking:** Built-in BFS model checking (`model { ... }`) caps exploration at `4,096` states—ideal for small protocol state machines (`Airlock`, `CircuitBreaker`), not huge unbounded state spaces.
- **Mutation auditor scope:** `aegis audit-spec` currently tests a fixed set of adversarial mutants (constant returns, parameter passthrough, branch swaps, `+1` off-by-one). Passing 100% of mutants is strong evidence against hollow contracts, *not* a mathematical proof of specification completeness.

---

## 3. Trusted Computing Base (TCB) & Security Boundaries

Even when `trust.json` reports `all_verified: true` and `axioms_used: 0`, the following components remain **trusted (unverified)**:

1. **The frontend & symbolic executor (`lexer.rs`, `parser.rs`, `checker.rs`, `verifier.rs`):** While `src/kernel.rs` (~350 LOC) independently re-checks emitted proof certificates, it trusts that the symbolic obligations accurately represent the parsed source semantics.
2. **Lowering & native compiler (`codegen.rs`, `rustc`, LLVM):** `#[verified_binary]` currently marks functions for zero-bounds-check lowering (`get_unchecked`) and kernel certification, **not** end-to-end x86-64 machine-code proof (unlike Rattle's x86 model). Bugs in `codegen.rs`, `rustc`, or LLVM are outside the proof boundary.
3. **Human/Auditor Specifications (`.spec.ag`):** A formal proof only proves the code matches the spec—if the spec itself misunderstands business intent, the bug will be faithfully proved.
4. **FFI Seams (`extern "rust"`):** External crates/functions are opaque to the verifier. Aegis tracks them transparently in `trust.json`'s `extern_seams` list, but does not verify their internals.
5. **Resource exhaustion & integer overflow:** Proofs do not currently eliminate stack overflow, OOM, or signed 64-bit wraparound in release arithmetic unless explicitly bounded by contracts.
6. **Effect lowering coverage:** `v0.3.0` wires real Rust `std` OS handlers for `Clock`, `Fs`, `Rng`, and `Worker`, while `Net`/`Proc`/`Sql` still require custom host shims or `extern "rust"` bindings (`aegis sim` runs the full deterministic effect VM).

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
