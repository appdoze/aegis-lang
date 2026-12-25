# Ideas & Future Research Directions for Aegis

This document tracks concrete feature ideas, architectural inspirations from **Blood**, **Rattle**, **Goose**, and **Rust**, and brand-new **AI-native** concepts for evolving Aegis beyond `v0.2`.

---

## 1. Verification & Formal Methods Ideas (Rattle + Verus/Dafny Inspired)

- **Pluggable Z3 / CVC5 SMT Bridge (`--solver z3`):** Automatically invoke Z3 or CVC5 on the `.smt2` obligations Aegis already emits, unlocking nonlinear arithmetic, bitvectors, quantified array invariants (`forall`), and modular arithmetic while keeping the zero-dependency built-in solver as the instant offline fast path.
- **Verified Lowering / Translation Validation for `#[verified_binary]`:**
  - *Path A (LLVM Translation Validation):* Run an Alive2-style equivalence check verifying that LLVM's optimized IR for `#[verified_binary]` functions refines Aegis's CSIR.
  - *Path B (Tiny Verified Kernel Emitter):* Add a small, audited x86-64 / ARM64 / WASM-core backend strictly for pure `#[verified_binary]` leaf kernels (parsers, codecs, crypto) linked directly alongside LLVM-compiled application code.
- **Termination & Resource-Budget Proofs (`decreases`, `needs { Fuel, Alloc }`):**
  - `decreases { hi_i - lo_i }` clauses proving every loop and recursive function terminates.
  - Static/checked resource effects like `needs { Alloc(<= 4KB), Fuel(<= 10_000) }` to sandbox untrusted AI-generated plugins against infinite loops or memory bombs.
- **Interactive Proof Stepper via MCP (`aegis_prove_step`):** Let an AI agent step through a failing obligation interactively (inspecting active assumptions, trying a lemma, or narrowing a counterexample) without re-running the whole file.
- **Checked Integer Overflow Modes:** Prove arithmetic stays within `i64`/`u64` bounds in `#[verified]` functions (eliminating silent wraparound bugs in release builds).

---

## 2. Memory Layout, Speed & Concurrency Ideas (Goose + Blood Inspired)

- **Flat Pointerless Inline Data + Narrow Relative Offsets (Goose):**
  - Store nested structs, strings, and arrays in contiguous blocks with 1-, 2-, or 4-byte relative offsets instead of 64-bit pointers.
  - Pair with `#[verified_binary]` to generate **formally verified zero-copy deserializers** (`load_verified(bytes)` proving every offset is in-bounds and acyclic—like verified FlatBuffers built into the language).
- **Variable-Sized Packed Enums (`@packed_enum`, Goose):** Opt-in compact ADT containers storing each variant at its actual size rather than the largest variant (up to 4× smaller / 2× faster on AST/event workloads).
- **Compile-Time Struct-of-Arrays (`@derive(std.SoA)`, Blood) + Safe Portable SIMD (`std.simd`):** Zero-`unsafe` vectorized loops where loop invariants erase bounds checks and unlock clean AVX2/NEON/WASM-SIMD codegen.
- **Statically Checked Multi-Frame Error Returns (`return err from outer` / `raises { E }`, Goose + Blood):** Eliminate repetitive `Result<T, E>` / `?` / `From` boilerplate across deep call stacks while staying statically checked and unwinder-free.
- **Real Bump-Pointer Arena Allocator in Codegen:** Lower `arena name { ... }` to a real contiguous bump allocator with O(1) pointer-reset teardown and grow-stable references (Goose-style), rather than just lexical Rust scopes.
- **Structured Concurrency (`all`, `race`, `race_ok`, `scope`, Blood) + Deterministic Scheduler (`aegis sim`):** Combine Blood's structured cancellation scopes with Goose's share-nothing actors and Aegis's deterministic discrete-event simulator so every concurrent test is 100% seed-reproducible.

---

## 3. Brand-New AI-Agent-Native Ideas

- **Distributed Content-Addressed Proof Cache (`aegis cache`):**
  - Index every verified function certificate and SMT result by its canonical SHA-256 semantic hash (`ast::canonical_fn_body_hash`).
  - Formatting edits, comments, variable renames, or unrelated file edits reuse cached proofs in `<1ms`—and teams/AI agent fleets can share a read-only proof cache across CI.
- **Adversarial Multi-Agent Verification Loop (`aegisd`):**
  - Native orchestration for three isolated roles:
    1. **Spec-Auditor Agent** writes `.spec.ag` and iterates until `aegis audit-spec` reaches 100% mutant kill rate.
    2. **Red-Team Mutant Agent** tries to synthesize subtle edge-case bugs that slip past the spec.
    3. **Coder Agent** runs locked under `--impl-only` until `aegis check`, `aegis sim`, and `trust.json` all pass.
- **Automatic Loop-Invariant Synthesis Helper (`aegis_synth_invariant`):** An MCP tool that proposes candidate linear invariants from loop init/cond/step patterns, immediately filters them through Hoare-logic entry + inductive checks, and hands verified invariants back to the agent.
- **Built-In Shrinking Property Testing (`#[proptest]`):** Automatically fuzz L1/L2 functions (and `extern "rust"` FFI seams!) and delta-shrink failing inputs to the smallest counterexample before handing them to an agent.
- **Token-Cost & Agent-Loop Profiler (`aegis profile-tokens`):** Measure exact context-slice byte/token reduction, retry count per feature, and verification latency so teams can benchmark how efficiently AI agents ship verified code in Aegis vs. Rust/Python.
- **Gradual Rust-to-Aegis Importer (`aegis import-rust`):** Extract hot or security-critical pure Rust functions into Aegis `.ag` + `.spec.ag` stubs, prove them `#[checkfree]`, and link them back into an existing Cargo project via `extern "rust"` seams.
- **Compact WebAssembly & Native UI Target:** Add a `--target wasm32` lowering path (leveraging Aegis's minimal runtime and zero-bounds-check loops for tiny gzipped WASM modules) and explore Blood-style declarative UI driven by pure state reducers + typed effects.
- **LSP + Real-Time Inline BCE / Verification Decorations:** Highlight `ELIDED` vs. `RETAINED` bounds checks, inferred `view` origins, active `needs` capabilities, and kernel certificate status directly in editors.
