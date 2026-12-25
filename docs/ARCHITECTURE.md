# Aegis: Architecture for an AI-Native Systems Programming Language

> **Design Thesis:** Fusing **Blood's** fast, lifetime-free ergonomics, typed effects, and built-in testing with **Rattle's** machine-checked contracts and verified lowering—wrapped in a new **AI-first toolchain** designed around how coding agents actually write, debug, verify, and ship software.

---

## 1. Core Problem: Why Neither Blood, Rattle, nor Rust Alone Is Optimal for AI

| Language | What It Solves Well for AI | Where AI Agents Still Fail |
| :--- | :--- | :--- |
| **Rust** | Massive LLM fluency, audited ecosystem (`crates.io`), cross-platform LLVM speed | Lifetime/borrow-checker churn, slow compile cycles, implicit side effects, no native logic/contract verification |
| **Blood** | No `'a` lifetimes (`view T`), sub-second incremental checks, typed effects, refinements, model checking, safe SIMD, small WASM | No mathematical proof system for critical kernels, pre-alpha ownership gaps, small ecosystem |
| **Rattle** | Machine-checked `requires`/`ensures` contracts down to x86-64 bytes, zero runtime bounds checks | Unmaintained, x86-64 Linux only, huge bootstrap cost, no LLVM/WASM/ecosystem, proof overhead for everyday code, vulnerable to AI writing *weak* specs |

**Aegis's core architectural insight:** Don't force an all-or-nothing choice between *fast multi-platform LLVM code* and *end-to-end formally verified binaries*. Instead, build a **Content-Addressed Semantic IR** with a **4-Level Graduated Verification Ladder**, **anti-gaming spec locks**, a **deterministic simulation runtime**, and a **Compiler-as-an-Agent-Oracle (MCP/JSON) interface**.

---

## 2. System Architecture Overview

```mermaid
flowchart TD
    subgraph Agents["AI Agent & Human Layer"]
        SpecAgent["Human / Spec-Auditor Agent (.spec files)"]
        CodeAgent["Coder Agent (.ag impl + proofs)"]
        Oracle["Compiler-as-MCP-Oracle (JSON / Slices / Counterexamples)"]
    end

    subgraph Frontend["Aegis Frontend & Semantic Store"]
        Parser["Canonical Zero-Ambiguity Parser"]
        Origin["Origin & Linearity Checker (No 'a Lifetimes)"]
        Effects["Typed Effects & Capability Checker"]
        Store["Content-Addressed AST / Proof Cache"]
    end

    subgraph Verify["4-Level Graduated Verification Engine"]
        L0["L0: Memory, Origin & Effect Safety"]
        L1["L1: Refinements, Property Tests & Model Checker"]
        L2["L2: Auto-SMT Contracts (Z3 / CVC5)"]
        L3["L3: Tiny Proof Kernel (AnTT-style) + Spec Mutation Audit"]
    end

    subgraph Backends["Multi-Tier Execution & Compilation"]
        Sim["Deterministic Simulation Runtime (Effect Replay & Fault Injection)"]
        Dev["Fast Dev Backend (<100ms Incremental)"]
        LLVM["LLVM Release Backend (x86-64, ARM64, WASM, GPU/UI)"]
        VBack["Verified Lowering / Translation Validator (Critical Kernels)"]
        RustFFI["Contracted Rust/C Interop Seam"]
    end

    SpecAgent --> Parser
    CodeAgent --> Parser
    Parser --> Origin --> Effects --> Store
    Store --> L0 --> L1 --> L2 --> L3
    Verify --> Oracle
    Oracle --> CodeAgent
    Store --> Sim
    Store --> Dev
    Store --> LLVM
    L3 --> VBack
    Effects --> RustFFI
    Verify --> Receipt["trust.json (Signed Trust & Capability Receipt)"]
```

---

## 3. What We Fuse from Blood & Rattle

### A. Inherited from Blood (Ergonomics, Speed & Practical Verification)
1. **GC-Free Memory Safety Without `'a` Lifetimes:**
   * Compile-time **origin inference** (`view T`, `view str`, `[T]`) + explicit call-site `mut` and `move` + linear/affine types.
   * Eliminates the single biggest token sink for AI agents in Rust (lifetime parameter propagation).
2. **Typed Effects & Capability Security:**
   * Every side effect (`Fs`, `Net`, `Clock`, `Rng`, `Gpu`, `Alloc`) is declared in the signature via `needs { ... }`.
   * Pure functions have an empty effect set by default—making them trivially parallelizable, cacheable, and verifiable.
3. **Zero-`unsafe` Systems Performance:**
   * First-class portable safe SIMD (`std.simd`), `@derive(std.SoA)` struct-of-arrays layouts, and bounds-check elimination driven by loop invariants and refinements.
4. **Built-In Lightweight Verification:**
   * Refinement types (`type Port = u16 where self >= 1`), shrinking property tests, and finite-state model checking (`verify.spec`) built directly into the toolchain.

### B. Inherited from Rattle (Mathematical Rigor & Proof-Erased Overhead)
1. **First-Class Machine-Checked Contracts:**
   * `requires` (preconditions), `ensures` (postconditions), `invariant` (loop/data invariants), and `decreases` (termination proofs).
   * Safety checks (array indexing, integer overflow, division by zero) are discharged at compile time when proven—emitting zero-branch native code.
2. **Tiny Audited Proof Kernel:**
   * Complex proofs emit standalone proof terms checked by a minimal, auditable kernel (`<5,000 LOC`) rather than trusting millions of lines of compiler code.
3. **Formal Hardware Semantics for Critical Kernels:**
   * Functions marked `#[verified_binary]` bypass general-purpose unverified optimizations and lower through either a **verified x86-64/ARM64/WASM-core emitter** or **SMT translation validation** proving the machine code refines the IR.

### C. Inherited from Goose (Layout, Bounds Guarantees & Share-Nothing Isolation)
1. **`#[checkfree]` + `--bce-lines`:** Turns any surviving runtime bounds or division check into a compile error (`E_CHECKFREE_VIOLATION`) and emits machine-readable line-level BCE reports so AI agents can verify performance guarantees alongside correctness.
2. **Opt-In O(1) Scoped Data-Stack Arenas (`arena { ... }`):** Scoped memory regions with compile-time escape checking (`E_ARENA_ESCAPE`) and O(1) bulk teardown without forcing a global no-heap restriction.
3. **Share-Nothing Isolated Workers (`Worker.spawn_contained`):** Zero shared mutable memory across workers (`E_WORKER_SHARED_STATE` rejects borrowed views), eliminating data races and locks while containing worker crashes cleanly in both `aegis sim` and native execution.
4. **Future Layout Pillar (v0.3):** Flat pointerless inline records with narrow relative offsets + L3-verified zero-copy deserialization and opt-in variable-sized `@packed_enum` layouts.

---

## 4. The 4-Level Graduated Verification Ladder

Rather than forcing an agent to write dependent-type proofs for a CLI flag parser *or* leaving a cryptographic parser with only unit tests, every module/function declares its verification tier:

| Tier | Annotation | What Is Checked | Engine | Typical AI Use Case |
| :--- | :--- | :--- | :--- | :--- |
| **L0** | *(default)* | Memory safety, origin/borrow soundness, typed effects, no data races | Origin + Effect Checker | UI layout, scripts, rapid prototypes |
| **L1** | `#[tested]` | Refinement bounds, shrinking property tests, bounded state-space model checking | Built-in PropTest + Model Checker | Web APIs, business logic, state machines |
| **L2** | `#[contract]` | `requires`/`ensures`/`invariant`/`decreases`, overflow & bounds elimination | Auto-SMT (`Z3`/`CVC5`, zero manual proofs) | Data structures, serializers, auth middleware, billing |
| **L3** | `#[verified]` / `#[verified_binary]` | Full functional correctness + optional verified machine-code lowering | Proof Kernel + Verified Emitter / Translation Validator | Crypto, codecs (`zlib`), sandboxes, consensus, parsers |

> [!TIP]
> **Why this matters for AI:** Agents spend ~10× fewer tokens on L1/L2 than L3, while humans can mandate `#[verified]` *only* on the 5% of the codebase that defines the security or correctness boundary.

---

## 5. Brand-New AI-Native Features (Beyond Blood + Rattle)

To make Aegis genuinely *built for AI agents*, the language and toolchain introduce seven new architectural primitives:

### 1. Cryptographically Split Spec/Implementation Boundaries (Anti-Reward-Hacking)
AI agents frequently "cheat" tests or write tautological contracts that always pass.
* Specifications live in locked `.spec.ag` files (or signed header blocks) authored/approved by humans or an isolated **Spec-Auditor Agent**.
* The Coder Agent runs in `aegis mode --impl-only`: the toolchain **rejects any diff that weakens a `requires`/`ensures` clause, adds an `assume`/`axiom`, or expands an effect set** (`needs`).

### 2. Automated Spec-Mutation Auditing (`E_SPEC_TOO_WEAK`)
Before a contract is accepted as "strong", the compiler runs **Specification Mutation Analysis**:
* It synthesizes adversarial/mutated dummy implementations (returning constants, flipping inequalities, dropping edge branches, swapping fields) and checks if the contract accepts them.
* If a mutated bug still satisfies `ensures`, the compiler emits `E_SPEC_TOO_WEAK` with the exact surviving mutant—catching hollow specs automatically.

### 3. Compiler-as-an-Agent-Oracle (Native MCP / JSON Protocol)
Instead of raw stderr text meant for human eyeballs, `aegisd` runs as a persistent daemon exposing structured agent tools:
* `aegis context <symbol>`: Returns the **minimal semantic slice** (only exact types, effects, and contracts needed to edit `<symbol>`, cutting LLM input tokens by 70–90%).
* `aegis check --json`: Returns typed diagnostic objects with exact AST node IDs, unproved sub-goals, and candidate patch constraints.
* `aegis counterexample <goal_id>`: Extracts a **minimal concrete failing input + execution trace** from the SMT solver or model checker so the agent sees *why* its code failed in one turn.
* `aegis prove-step <goal_id>`: Interactive tactic/lemma stepper with sub-millisecond feedback.

```mermaid
sequenceDiagram
    participant Agent as Coder Agent
    participant Oracle as aegisd (Compiler Oracle)
    participant Verifier as SMT / Proof / Sim Engine

    Agent->>Oracle: context("parse_frame")
    Oracle-->>Agent: Minimal slice (types, .spec, effects — 420 tokens)
    Agent->>Oracle: apply_impl("parse_frame", code)
    Oracle->>Verifier: Check L0 -> L2 (cached by AST hash)
    Verifier-->>Oracle: Goal #3 failed (off-by-one when len == 0)
    Oracle-->>Agent: JSON { goal: 3, counterexample: { buf: [] }, line: 14 }
    Agent->>Oracle: apply_impl("parse_frame", fixed_code)
    Oracle->>Verifier: Re-verify only changed semantic hash
    Verifier-->>Oracle: Proved (18ms) + trust.json updated
    Oracle-->>Agent: PASS (L2 verified, 0 axioms, 0 bounds checks)
```

### 4. Content-Addressed Semantic & Proof Caching
Inspired by Unison and Blood's incrementalism, every function and proof is indexed by a **canonical semantic hash** (normalized AST + type signatures + contracts + dependency hashes):
* Reformatting, renaming local variables, or editing unrelated modules **never re-runs SMT solvers or proof checking**.
* Teams and AI fleets can share a **distributed Proof Cache**—once a lemma or stdlib contract is proven anywhere, every agent verifies it in `<1ms` by hash lookup (re-checkable on demand).

### 5. First-Class Deterministic Simulation Runtime (`aegis sim`)
Because **every** non-deterministic operation (`Clock`, `Rng`, `Net`, `Fs`, `TaskScheduler`) is an explicit typed effect:
* Any concurrent or distributed Aegis application can be executed inside a **deterministic single-threaded discrete-event simulator** with zero code changes.
* Built-in fault injection automatically permutes network delays, packet drops, disk write-tearing, clock jumps, and task interleavings.
* When a bug occurs 10,000 steps into a distributed test, `aegis sim` shrinks it and hands the AI agent a **1-line deterministic seed replay** (`aegis sim --replay 0x9f2a1c`).

### 6. Contracted Rust & C Interop (`extern "rust"`)
A new language fails if agents must rewrite TLS, SQLite, or HTTP from scratch.
* Aegis natively links **Cargo/Rust crates** through an explicit **Seam Boundary**:
  * Every imported Rust function must declare its Aegis `needs { ... }` effects and optional runtime/property boundary assertions.
  * The compiler records every FFI seam transparently in `trust.json`, letting teams ship production software on day one while incrementally migrating critical components to verified Aegis code.

### 7. Canonical, Low-Token, Zero-Ambiguity Syntax
Designed to minimize tokenization cost and syntax hallucination:
* **One way to write everything** (no competing closure/turbofish/macro dialects; formatting is enforced by the parser/AST printer).
* **Explicit call-site mutation & ownership** (`mut x`, `move y`) so an LLM reading a single function body immediately knows every state transition without jumping across files.
* **Signed Trust Receipts (`trust.json`)** emitted on every build: machine-verifiable JSON summarizing verification level per module, active capabilities (`Net`, `Fs`), FFI seams, and axiom count (`axioms: 0`).

---

## 6. Concrete Language Example (Blood + Rattle + Aegis Extensions)

### Locked Specification (`ring_buffer.spec.ag` — Human / Auditor-Owned)
```aegis
// L2 contract: auto-discharged by SMT; upgradeable to #[verified_binary]
spec RingBuf<T, const CAP: usize> where CAP > 0 {
    abstract len: usize
    invariant self.len <= CAP

    #[contract]
    fn push(mut self, move item: T) -> Result<(), T>
        needs {} // Strictly pure: no IO, no hidden allocation
        ensures match result {
            .Ok(()) => self.len == old(self.len) + 1 && old(self.len) < CAP,
            .Err(v) => self.len == old(self.len) && old(self.len) == CAP && v == item,
        }

    #[contract]
    fn peek(self, idx: usize) -> view T
        requires idx < self.len        // Caller proves bounds -> 0 runtime checks
        ensures result == old(self).at(idx)
}
```

### Implementation (`ring_buffer.ag` — Coder-Agent-Owned)
```aegis
struct RingBuf<T, const CAP: usize> where CAP > 0 {
    data: [Option<T>; CAP],
    head: usize where self < CAP,
    count: usize where self <= CAP,
}

impl<T, const CAP: usize> RingBuf<T, const CAP> {
    fn push(mut self, move item: T) -> Result<(), T> {
        if self.count == CAP { return .Err(move item) }
        let slot = (self.head + self.count) % CAP
        self.data[slot] = .Some(move item) // Bounds check erased via refinement + SMT
        self.count += 1
        .Ok(())
    }

    // No 'a lifetime annotation needed; origin inference ties `view T` to `self`
    fn peek(self, idx: usize) -> view T
        requires idx < self.count
    {
        let slot = (self.head + idx) % CAP
        self.data[slot].unwrap_proven()    // Proven non-None by invariant
    }
}
```

### Deterministic Effect Simulation Test (`net_sync.test.ag`)
```aegis
#[sim_test(seeds = 10_000, faults = [.NetDrop(0.05), .ClockSkew(50ms), .CrashRestart])]
fn test_raft_safety() needs { Net, Clock, Rng } {
    let cluster = Cluster.spawn(nodes: 5)
    cluster.run_random_ops(steps: 500)
    assert cluster.committed_logs_agree()
}
```

---

## 7. Compiler & Trust-Boundary Engineering (Solving the TCB Problem)

To avoid Rattle's 6-hour bootstrap wall while preserving real assurance:

```mermaid
flowchart LR
    Src["Source (.ag + .spec.ag)"] --> CSIR["Canonical Semantic IR (CSIR)"]
    CSIR --> Dev["Fast Dev Codegen (x86/ARM, <100ms)"]
    CSIR --> LLVM["LLVM -O3 (Production Cross-Platform & WASM)"]
    CSIR --> TV["LLVM IR Translation Validator (Alive2-style SMT)"]
    CSIR --> VK["Verified Kernel Backend (Small Trusted Emitter: x86-64 / ARM64 / WASM-core)"]
    LLVM --> TV
    VK --> BinV["Formally Verified Kernel Object (.o)"]
    LLVM --> BinP["Standard Production Binary"]
    BinV --> Link["Linker + Signed trust.json Manifest"]
    BinP --> Link
```

* **Fast Bootstrap:** The frontend, origin checker, effect checker, and dev backend are written in clean, modular Rust (or self-hosted Aegis once stable) so contributors/CI build the toolchain in **minutes, not hours**.
* **Hybrid Verification:**
  * Most modules compile through **LLVM** for full cross-platform speed (x86-64, ARM64, WASM, Windows/macOS/Linux).
  * `#[verified]` functions prove source/CSIR contracts via SMT + tiny proof kernel.
  * `#[verified_binary]` functions additionally run either **SMT translation validation** against LLVM's output or compile via a small verified backend to an object file linked directly into the main binary.

---

## 8. Pragmatic Implementation Roadmap (How You Could Actually Build This)

If you wanted to build Aegis for real rather than boiling the ocean on day one, the optimal build order is:

1. **Phase 1 — Core Language & Agent Oracle (Months 1–4):**
   * Minimal canonical syntax, origin inference (`view T`), typed effects (`needs`), refinement types (`where`), Cranelift dev backend, and `aegisd` JSON/MCP oracle + `aegis context`.
2. **Phase 2 — Deterministic Sim + Rust Interop (Months 5–8):**
   * `aegis sim` deterministic effect runtime + fault injection, built-in property testing/model checking, and contracted `extern "rust"` FFI so real apps can be built immediately.
3. **Phase 3 — L2 Auto-SMT Contracts & Spec Auditing (Months 9–12):**
   * Lower CSIR to Z3/CVC5 for `requires`/`ensures`/bounds-check elimination, content-addressed proof caching, locked `.spec.ag` mode, and `E_SPEC_TOO_WEAK` spec mutation auditing.
4. **Phase 4 — LLVM Release + L3 Verified Kernels (Year 2+):**
   * Full LLVM `-O3` + WASM backend, tiny proof-term kernel (`<5k LOC`), `trust.json` signed receipts, and verified lowering/translation validation for `#[verified_binary]` kernels.
