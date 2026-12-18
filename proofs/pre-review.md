# Stage 6 pre-review

The review covered [`fd12fb4a`](https://github.com/ahirner/perry-wit/commit/fd12fb4a) plus edits to write notifications and sparse symbol lookups. Its base was `f214f726`. This document records the findings and their resolution in [#187](https://github.com/ahirner/perry-wit/pull/187). The [proof inventory](README.md) defines the guarantees on the current branch.

## Findings

The reviewed diff spanned 250 files, with 22,641 additions and 4,669 deletions. The reviewer counted 9,057 lines across 57 files under `proofs/` and 2,181 inline verification lines in 38 production files. The verifier checked 1,183 items in 26 seconds on the review machine. The directory count included prose and tooling. The inline count excluded the crate-level macro definitions.

| Area | Finding | Resolution |
| --- | --- | --- |
| Forward facts | Using backward demand to narrow the interval of a growing loop counter excluded reachable values. Removing that restriction exposed four fuel regressions. | Preserve sound widening. Carry the in-bounds fact to the dominated cast. |
| Verification | Verus checks the compiler's Rust directly. Mutations of that Rust distinguish semantic defects, excess work and retained history. Broad annotations made routine edits depend on the proof crate. | Keep direct checks in three kernel families. Preserve the broad version at [`fa256222`](https://github.com/ahirner/perry-wit/commit/fa256222). |
| Packaging | The Python driver fetched a release archive and relied on the workspace Rust version. | [The Nix package](verus.nix) pins the archive per host, Z3 and a matching Rust sysroot. The compiler builds independently. |
| Addressing | Row materialization and fact addressing use a 64-bit host assumption. | State the precondition on subscription registration. The wasm32 compiler build has execution coverage. Worklist checks also use execution tests. |
| Review scope | The original change combined solver, runtime, generator, memory and verification work. | Keep the measured compiler changes together. Separate the [ownership comparison](stage5.md) and this audit from the current guarantees. |

## Guarded indices

A loop test proves `0 ≤ i < length ≤ u32::MAX` at the indexed read. The global interval can still reach `i128::MAX`. The original cast lost the guard. The generated float conversion then paid eight extra instructions per read to preserve wrapping.

[Bounds analysis](../crates/perry-mir/src/ranges.rs) marks the cast of the proven operand. [Code generation](../crates/perry-codegen/src/numeric.rs) emits `i32.trunc_sat_f64_u` at that cast. [The loop exit](../tests/integration/optimization_test/boundaries.rs) still wraps a step of 4,294,967,297. A blanket unsigned assumption also breaks `-1 >>> 0`. Compact integer tag lookup removes the residual data-layout penalty in the records case.

| Invocation fuel | [Stage 5](https://github.com/ahirner/perry-wit/commit/2a4cde13) | [Pre-fix](https://github.com/ahirner/perry-wit/commit/8fa7432b) | [Measured snapshot](../tests/benchmark.json) | Change from Stage 5 |
| --- | ---: | ---: | ---: | ---: |
| Incoming stream, 4 MiB | 159,689,773 | 193,244,418 | 159,689,773 | 0 |
| Byte indexing, 10⁶ | 87,171,600 | 95,171,607 | 87,171,597 | −3 |
| Push numbers then sum, 10⁶ | 115,796,607 | 123,796,583 | 115,796,607 | 0 |
| Push records then sum, 10⁶ | 710,546,438 | 719,801,460 | 710,546,438 | 0 |

## Annotation budget

The pre-review classified 358 contracts. Inherent methods and free functions accounted for 250. Adapter traits accounted for 79. Only three annotations sat on trait implementations. A shared trait saved lines when multiple implementations shared a law.

| Historical subsystem | Rust files | Inline lines | Production file lines including annotations |
| --- | ---: | ---: | ---: |
| Runtime lookup | 3 | 71 | 338 |
| Numeric lattice and MIR specialization | 12 | 654 | 2,390 |
| Descriptor propagation and invalidation | 16 | 1,115 | 3,796 |
| Structural types | 7 | 332 | 1,235 |

The review found 1,153 contract lines, 484 proof-block lines, 38 ghost snapshots, 213 loop annotations, 55 import lines, 84 shims and 154 other conditional lines. It counted 133 lines of executable scan plumbing separately.

In an isolated `unions.rs` trial, centralizing imports, predicates and broadcast lemmas reduced inline verification from 110 to 24 lines. The proof module grew from 270 to 495. Combined verification grew by 139 lines. The executable verifier bodies stayed identical.

The trial also established several limits on that toolchain.

- Unannotated executable functions exposed no useful postconditions to proof wrappers. The no-cheating check rejected assumed specifications.
- Closure contracts needed expression attributes that stable Rust rejected. Simple loops over ranges, slices and sets worked. A counted iterator using prophetic borrows still needed a terminal-miss argument.
- Named predicates needed explicit extensional equalities. Broadcast groups needed acyclic module dependencies.

## Rust MIR trial

The trial used [hax 0.5.1](https://github.com/pereq-dev/hax/releases/tag/cargo-hax-v0.5.1) and its [Lean backend](https://pereq.dev/hax/manual/lean/quick_start/). [Charon](https://github.com/AeneasVerif/charon/releases/tag/nightly-2026.12.03) extracted Rust compiler MIR. [Aeneas](https://github.com/AeneasVerif/aeneas) translated it to Lean. The trial used Aeneas revision `cfd79c8`, [hax-lean 0.3.46](https://github.com/pereq-dev/hax-lean/tree/v0.3.46) and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0).

### Carrier inclusion

An isolated Cargo crate linked the production [numeric](https://github.com/ahirner/perry-wit/blob/8c5542b1/runtime/abi/src/layout/numeric.rs) and [join](https://github.com/ahirner/perry-wit/blob/8c5542b1/runtime/abi/src/join.rs) sources unchanged. The extraction root was `Integer::exact_common`. Stable Cargo ran the witness in the ABI crate. Extraction used Rust nightly 2026-11-25 with `rustc-dev` and the default sysroot. The crate wrapper, toolchain difference, extractor and library models are trust boundaries.

Lean used an independent table of the eight integer intervals. For all 64 ordered pairs, evaluation must succeed. A result must include both inputs and fit inside every common carrier. An absent result requires that no carrier covers both. The theorem used only `propext`, `Classical.choice` and `Quot.sound` as Lean axioms.

Changing `self.limits().include(other)` to `self.limits().include(self)` in Rust returned `Some(U8)` for `(U8, I8)` instead of `Some(I16)`. Re-extraction changed the operand in generated Lean. Both generated programs built. The identical theorem rejected the mutant on `0 ≤ −128`.

| Trial artifact | Size |
| --- | ---: |
| Independent Lean theorem and model | 40 lines |
| Handwritten Lean adapters for `Ord.min` and `Ord.max` | 11 lines |
| Cargo wrapper, witness and Nix nightly selection | 8 + 5 + 4 lines |
| Generated Lean and project templates including toolchain selection | 353 lines |
| Extracted control LLBC | 491,766 bytes |

The warm control took 1.36 seconds to extract, 1.41 seconds to build and 6.45 seconds to check. These figures exclude tool downloads, Lake dependency resolution and the initial library build. The local Lake packages occupied 7.9 GiB. [Tool pinning](https://pereq.dev/hax/manual/tools/) and the nightly Rust selection would require a separate package closure for CI.

### Feasibility limits

| Production boundary | Trial result |
| --- | --- |
| Property read | The extracted functions and types occupied 630 lines. Lean lacked 19 calls to `null_mut` and two address operations. The pinned [pointer model](https://github.com/pereq-dev/aeneas/blob/cfd79c8dfbf5c40cce1fb0bcf0cd0698ba648139/backends/lean/Aeneas/Std/RawPtr.lean#L9-L15) stores a pointee value. A byte alone cannot distinguish arbitrary object identities. |
| Scan | Aeneas rejected the arrow type in `PhantomData<fn(K)>`. A diagnostic copy using `PhantomData<K>` lacked deque operations. Its extracted probe returned the key and unchanged state, with no evidence of reads. |
| Complexity | Distinguishing an extra traversal requires a trusted cost semantics for the translation or explicit access evidence. The finite carrier theorem establishes neither. |

## Decision

Option 2 keeps the high-value Verus kernels for property observations, descriptor delivery and structural storage. The separate CI job uses the same Rust bodies as Cargo. The scalar extraction trial demonstrates linkage and mutation sensitivity on one operation. It leaves lookup identity and access counts unresolved, so Option 4 would still require the Verus boundary.

Full-scope centralization (Option 1) exceeded the combined budget even when annotations moved successfully. Semantic checks alone (Option 3) lost the ability to reject an extra scan or retained history independently of the result. Peripheral operations retain executable regressions. The [ownership reference](ownership.md) distinguishes those from checked operations.
