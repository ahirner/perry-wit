# Perry-WIT Architecture

Perry-WIT compiles static TypeScript into WASI 0.3 components through Perry HIR, typed SSA MIR built on [pliron](https://github.com/pliron-org/pliron), and core WebAssembly.

## Pipeline

The resolved WIT world feeds seven of the eight compiler stages:

```text
                 ┌────────┬──────────┬────────────┬─ resolved WIT world ─┬─────────┬─────────┐
                 ▼        ▼          ▼            ▼                      ▼         ▼         ▼
TypeScript ─► Source ─► Infer ─► Elaborate ─► Contract ─► Optimize ─► Codegen ─► Link ─► Component ─► .wasm
                 1        2          3            4           5          6         7         8
```

| Stage | Representation | Role |
| :--- | :--- | :--- |
| 1. Source analysis | TypeScript AST and Perry HIR | Loads source files, resolves generated declaration imports, binds WIT exports and resource classes, lowers `using` disposal scopes and `for await` loops, and lowers to Perry HIR (which normalizes lexical bindings, destructuring, closures, and class syntax). |
| 2. Inference | Perry HIR and solved instances | Binds source imports to WIT names already indexed in `WorldTypes`. The solver interns types in `TypeTable` and records dispatch targets and resource operations per HIR expression in each reachable instance. Specializations borrow function bodies, parameter defaults, and class fields from source declarations. |
| 3. Elaboration | Typed SSA MIR | Projects all reachable specializations upfront (eager MIR) from solved per-site decisions, preserving JavaScript evaluation order and emitting closure environments, captured-variable boxes, dispatchers, promise reactions, timers, resource operations, and `try`/`catch`/`finally` unwinding blocks. |
| 4. Contract binding | pliron MIR and WIT | Validates export arity, sync/async agreement, and 64-bit `bigint` boundaries, constraining export numeric domains before optimization. After optimization, rebinds each export to its specialized implementation and validates top-level command statements. |
| 5. Optimization | SSA MIR | Runs four ordered phases over MIR: preparation, a cleanup fixed-point loop, unwrap CSE and bounds folding followed by a second cleanup fixed-point loop, and ownership and lifetime lowering. |
| 6. Code generation | Core Wasm (`pliron-wasm`) | Validates structural export compatibility, splits `async` functions into stackless ramp and step functions, inserts GC safe points and Canonical ABI marshalling, structures control flow with Ramsey's dominator-tree method [[1]](#ref-1), folds single-use values onto the operand stack, and colors WebAssembly locals. |
| 7. Linking | Linked core Wasm | Traces reachability from emitted helper imports and conditional `cabi_realloc` requirements, compacts type signatures, relocates surviving `#![no_std]` runtime and standard-library functions into direct local calls, folds constant library relocations, and validates the stackless WebAssembly profile. |
| 8. Component encoding | WASI 0.3 component | Embeds WIT metadata, encodes Canonical ABI [[2]](#ref-2) component wiring via `wit-component` (injecting and hiding a temporary unit-future anchor when promise signals are used), validates the stackless component profile, and strips custom sections by default. |

Top-level statements collect into one function: an async `wasi:cli/run` body in a command-only module, or a one-time module initializer when exports or resources are present. Without top-level `await`, the initializer runs synchronously on first entry to any export or command. With top-level `await`, commands and async exports await it once and synchronous exports are rejected. Module-level bindings persist across calls in static linear memory.

For `perry:http-handler`, the frontend lowers the source and its injected `handle` adapter against the caller's SDK world. The embedded `wasi:http/handler@0.3.0` world supplies the component's export ABI. The export task stays alive until the host finishes reading the streamed response body.

## Workspace

The compiler workspace separates these responsibilities:

| Crate | Responsibility |
| :--- | :--- |
| `perry-contract` | Traverses resolved WIT contracts and defines TypeScript and export naming conventions. |
| `perry-frontend` | Implements Stages 1–3: loads modules, reads Perry HIR, binds WIT exports and resource classes, runs fixed-point inference and specialization, elaborates eager SSA MIR, and generates WIT TypeScript declarations. |
| `perry-mir` | Defines typed executable MIR, `ProgramFacts`, and the four-phase optimization pipeline. |
| `perry-codegen` | Lowers MIR to `pliron-wasm`, inserts async splits, GC safe points, and Canonical ABI adapters, and reports allocation tiers. |
| `perry-wit-diagnostics` | Holds source spans, error categories, and portable diagnostics. |
| `pliron-control` | Provides control-flow operation macros, SSA liveness analysis, and Tarjan SCC graph utilities shared across dialects, codegen, and the linker. |
| `pliron-wasm` | Implements the Wasm SSA dialect and core-Wasm backend: CFG reducibility, Ramsey structuring, operand-stack folding, local coloring, peepholes, and binary encoding. |
| `perry-rt-build` | Reads runtime package metadata to build embedded Wasm runtime modules and compile WAT JSON codecs. |
| `perry-wit` | Orchestrates WIT loading, contract binding, HTTP handler adaptation, runtime linking, component encoding, and the CLI and SDK surfaces. |
| `perry-conformance` | Runs differential capability and contract suites comparing Wasmtime execution against Node.js. |

`perry-frontend` owns Stages 1–3 and returns a concrete SSA MIR module alongside the functions bound to world exports. Source parsing, type inference, record identity, closure lowering, specialization, and JavaScript evaluation order belong to the frontend. Numeric refinement, interprocedural effects, heap and lifetime optimization, WebAssembly lowering, Canonical ABI marshalling, linking, and component encoding belong to the stages below it.

## Type inference

The inference engine indexes templates, locals, storage cells, and call sites into dense tables and iterates a monotone worklist solver to fixed point.
`[]` creates an array cell. An empty object initializer creates a dictionary cell when its local needs type inference and is never reassigned. A direct `return {}` yields an empty record. `new Promise` and promise reactions create promise cells. Index writes check numeric array indices or string dictionary keys and infer value types across branches, loops, and local aliases. Arrays can widen to value unions. Inferred dictionaries require one value type (primitive when read) and collapse to empty closed records on direct return of that local. Explicit `Record<string, V>` and index signatures accept optionals and value unions.

A function identity names its template and capture owner. Capture-free functions lower to zero-sized values or tagged function unions with MIR dispatchers. Escaping closures allocate a nominal MIR record passed as an implicit environment parameter and read captures from that layout. Mutable or deferred bindings shared across closures live in single-field cell records.

Dictionaries lower to arrays of key-value entry records, so MIR heap analysis models dictionary values uniformly with array elements. That analysis marks parsed JSON results, spread or order copies, external parameters, and overflowed alias sets as open summaries. Whenever a dictionary or record transitively reaches an open summary and downstream stringification or added fields would observe residue, the optimizer skips JSON round-trip normalization while runtime record headers retain the original JSON graph.

A value union holds a number, string, boolean, and up to one object alternative (either a plain record shape or `Uint8Array`), with `number | string` as the common case. Each boxed value stores a static type tag, a traced reference slot, and an eight-byte payload (plus a second traced JSON slot when JSON retention is active), and operators, property reads, and `typeof` checks branch on the tag. Mixed arrays store every element with this tagged layout.

## Optimization

`ProgramFacts` infers numeric refinements (integer type and interval with two-step loop widening on SSA values), purity and allocation effects, parameter escape provenance, receiver presence, regex origins, promise outcomes, and heap summaries across functions, including recursive call cycles. The numeric analysis propagates ranges forward and bitwidth demand backward [[3]](#ref-3).
Numeric refinements select native `i32`, `i64`, `f64`, or lossless tagged 64-bit `perry.numeric` (`(tag: i32, payload: i64)`) representations, specialize both synchronous and asynchronous callees for integer argument types known at call sites (keeping `perry.numeric` and promise-result specialization synchronous), and elide bounds and density checks on proven in-bounds array reads and stores, `Uint8Array` reads, and string indexing.

The MIR optimization pipeline runs four ordered phases:

1. **Preparation**: `mem2reg`, non-null receiver proofs, `JSON.parse(JSON.stringify(x))` normalization, `ProgramFacts` specialization, bounded leaf inlining, and promotion of read-only record parameters in internal synchronous functions to one argument per field read.
2. **Cleanup fixed point**: optional canonicalization, SCCP, block-argument simplification, closed non-escaping record SROA followed by `mem2reg`, DCE, counted-loop folding, and CFG simplification repeated to fixed point (guarded in debug and test builds by a lexicographical IR complexity measure).
3. **Bounds elimination**: dominator-scoped unwrap CSE and range-based bounds folding, followed by a second cleanup fixed-point run.
4. **Ownership lowering**: array concatenation fusion, uniquely owned in-place string and array append reuse, Unicode scalar character lowering across comparisons, length checks, and appends, append fast-path expansion, and synchronous frame-lifetime assignment.

Shared WAT codecs use static layout descriptors for `JSON.parse` and `JSON.stringify` on known shapes. A stringify/parse pair can become a deep copy if intermediates are single-use, a compatible copy plan preserves observable fields, and intervening effects preserve the stringify snapshot.

## Code generation

Optional values reserve sentinel encodings inside the value's own representation: signaling-NaN payloads `0x7ff0000000000001` to `0x7ff0000000000003` for `undefined`, `null`, and omitted properties in `f64`, addresses `0` to `2` for heap references (including value unions), `2` to `4` for booleans, and tags `3` to `5` for two-register `perry.numeric` values. WebAssembly arithmetic produces quiet NaNs exclusively, keeping every computed number disjoint from these sentinels.

Throwing functions return a WebAssembly multi-value exception status. `try`/`catch`/`finally` blocks branch on non-zero status to shared unwinding blocks while letting `process.exit` bypass user handlers.

In `pliron-wasm`, irreducible CFGs receive guard dispatch before Ramsey's dominator-tree structuring [[1]](#ref-1). Constants rematerialize at use sites, single-use expressions in the same basic block stay on the WebAssembly operand stack when effect and trap ordering permits, and remaining values share WebAssembly locals across non-overlapping live ranges via interference-graph coloring with branch-argument coalescing.

Canonical ABI boundary lowering emits core export wrappers directly in code generation: `<export>` (plus `cabi_post_<export>` for task-scoped synchronous exports) and, for each async export, the callback ABI entry points `[async-lift]<export>` and `[callback][async-lift]<export>` backed by an internal completion function. The linker re-exports `cabi_realloc` from the runtime whenever the world's boundary requires host-initiated guest allocation.

## Memory

A component has one linear memory backed by the `talc` allocator. `perry-wit --explain-tiers` reports its module-wide heap strategy and per-function statistics.

- **Task regions** apply with memory checks off when emitted MIR contains no resource types or module initializer and `ProgramFacts` proves bounded allocation without suspension or reentry. Each task-scoped export bump-allocates in chunks growing from 4 KiB to 64 KiB, assigns allocations above 16 KiB a dedicated chunk, and frees all chunks in bulk on exit (`cabi_post_<export>` for task-scoped synchronous exports, while pure scalar exports bypass task setup).
- **Precise collection** otherwise. Objects up to 512 bytes including their 8-byte header (504-byte maximum payload) allocate from non-moving, 1 KiB-aligned pages (960-byte usable payload, reserving 64 bytes for allocator metadata) across 11 size classes (powers of two and three-quarter midpoints) with mark bitmaps and lazy sweep. Larger objects receive dedicated 1 KiB-rounded pages that are marked during tracing and freed immediately upon collection when dead. Each record type carries a static pointer-offset descriptor so tracing skips opaque byte buffers and scalar payloads. Compiled safe points clear dead references in suspended frames, publish exact live roots, and can collect mid-call. Task-end collection requires an empty root stack, no live host pins, and no registered tasks. It then runs if forced or due, or if all global roots are null.

Non-escaping scalar records in synchronous functions that still require an address pack into one per-function activation frame (up to 448 bytes), reusing slots across loop iterations. Under precise collection the frame frees on return, while under task regions it reclaims with the task.
For streams, backward liveness analysis detects operations whose results die before the next operation of the same class in a function: `reader.read()` leases and reuses one promise, `{ done, value }` record, `Uint8Array` view, and 8 KiB chunk buffer in constant memory, whereas `writer.write()` leases one promise.

Strings store validated UTF-8 bytes with cached Unicode scalar counts (precomputed in static data for literals) so ASCII indexing reads bytes directly and non-ASCII indexing scans with a cursor.
Canonical ABI return areas are zero-initialized and rooted before the host populates them, and export adapters release canonical scratch storage only after `task.return` completes (or streamed HTTP responses finish) or all pending host operations acknowledge cancellation.

Static data starts at address `16` above the reference sentinels, relocated library data begins at `max(data_end, 1024)`, and the shared scratch stack sits above it. The allocator claims the remaining bytes of the initial 64 KiB page before growing memory, keeping small components within a single page.

## Async

Code generation splits each `async` function into a ramp function and a resume-state step function. Backward liveness spills values whose live ranges cross an `await` into the heap-allocated coroutine frame. Awaiting an already-settled promise continues inline.

Each pending promise holds a task record with its settlement state, outcome, and an intrusive observer list whose nodes live directly inside suspended coroutine frames or combinator records. Settled outcomes stay retained for repeated observation [[4]](#ref-4), §3, so later observers borrow them directly.
Guest-settled promises (`new Promise`) allocate pending task records settled through synthesized `resolve` and `reject` handles. `.then`, `.catch`, and `.finally` register reaction tasks on the input promise, and timers (`setTimeout`, `setInterval`, `setImmediate`) suspend on WASI monotonic clocks.
Observers awaiting the same promise share one embedded WASI 0.3 unit-future signal handle and resume in FIFO registration order.
`Promise.all`, `allSettled`, and `race` register as observers of their inputs and count settlements, advancing arbitrarily deep dependency chains through host events with bounded guest stack depth.
Commands (`wasi:cli/run`) drain pending timers, filesystem transfers, fetch requests, and stream I/O before exiting. Async library exports cancel detached work at return. An existing rejection takes precedence, and cancellation turns an otherwise successful return into an error. The export reports the error through a compatible WIT error channel or traps. Losing combinator branches cancel silently.

Web streams support default and BYOB readable stream readers (`ReadableStreamBYOBReader`) as well as writable streams over standard output and error (`Writable.toWeb`). Readable readers decouple public read promises from native transfer completion: releasing a reader lock rejects pending reads (requeuing in-flight bytes onto the stream for BYOB readers), explicit cancellation retains native transfer owners and pinned buffers until host acknowledgement, and `for await` lowers to nested `try`/`finally` cleanup that cancels and unlocks the synthetic reader on early exit.

## Runtime

A separate Cargo workspace houses 13 freestanding `#![no_std]` runtime and standard-library crates:

- **Core layers**: `perry-abi` supplies binary layouts, pure UTF-8/numeric/JSON algorithms, and the WebAssembly panic handler. `perry-rt-sys` supplies guest imports, checked memory views, and native host stand-ins. `perry-runtime` owns the heap allocator, task regions, precise collector, tasks, promises, abort signals, strings, arrays, exceptions, console/environment/clock I/O, and resource state.
- **Standard-library modules**: `perry-std` (string methods, `Uint8Array`, `TextEncoder`/`TextDecoder`, `BigInt`, radix parsing, `Math.random`/`crypto`, compiled DFA/NFA regex execution, JSON helpers, exceptions), `perry-web` (`fetch`, HTTP server handler, `Headers`/`Request`/`Response`, `URL`/`URLSearchParams`, `ReadableStream`/`WritableStream`), `perry-fs` (`node:fs/promises` over WASI filesystem), `perry-text` (Unicode casing), `perry-normalization` (Unicode normalization), `perry-fetch` (URL normalization and HTTP validation), `perry-number` (`Number::toString` formatting), `perry-decimal` (`parseFloat` and `Number(string)` `f64` parsing), `perry-json` (graph parser, lexical cursor, and WAT descriptor codecs), and `perry-time` (calendar math, `Date`, and `Temporal`).

Artifact packages declare their builds in Cargo metadata. `perry-rt-build` reads those declarations, compiles `wasm32-unknown-unknown` shared-library artifacts (`--shared`, `--no-entry`, `--import-memory`, `--strip-debug`, and an allow-undefined list for `__heap_base`), and compiles the WAT JSON codecs. The compiler build script embeds the resulting modules and pinned WASI WIT packages so compilation stays self-contained. `PERRY_PREBUILT_RUNTIME_DIR` substitutes a directory of prebuilt runtime modules.

Runtime release builds optimize each artifact as one unit: optimization level 2, fat LTO, one codegen unit, aborting panics, and stripped symbols. The `compact` profile applies size optimization (`opt-level = "z"`) to the bounded runtime artifact. Target-specific Cargo configuration applies position-independent code to WebAssembly dependencies.

During linking, a reachability pass starting from emitted `"__perry_helper"` imports omits unreachable library functions and element entries (preserving each linked library's indirect-table offset), folds constant library relocation globals into `i32.const` instructions, deduplicates type signatures, and relocates surviving functions into direct local `call` instructions that share the guest module's linear memory, scratch stack, and heap.

Runtime crates with native test harnesses run host unit tests in the runtime workspace. All embedded runtime and standard-library modules are verified through the linker, the Wasmtime integration suite, and `perry-conformance`.

## References

1. <a id="ref-1"></a>N. Ramsey. [*Beyond Relooper: Recursive Translation of Unstructured Control Flow to Structured Control Flow (Functional Pearl)*](https://doi.org/10.1145/3547621). Proceedings of the ACM on Programming Languages 6(ICFP), 2022.
2. <a id="ref-2"></a>WebAssembly Community Group. [*Canonical ABI Explainer*](https://github.com/WebAssembly/component-model/blob/main/design/mvp/CanonicalABI.md). WebAssembly/component-model, living design document.
3. <a id="ref-3"></a>M. Stephenson, J. Babb, S. Amarasinghe. [*Bitwidth Analysis with Application to Silicon Compilation*](https://doi.org/10.1145/349299.349317). ACM PLDI, 2000.
4. <a id="ref-4"></a>B. Liskov, L. Shrira. [*Promises: Linguistic Support for Efficient Asynchronous Procedure Calls in Distributed Systems*](https://doi.org/10.1145/53990.54016). ACM PLDI, pp. 260-267, 1988.
