# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests, mutations and measurements provide separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, delivery phases, widths, demand and their optional forms. |
| [Integer coverage](numeric.rs) | R2 | Coverage selects the narrowest fitting 8, 16, 32 or 64-bit integer, preferring unsigned for nonnegative intervals. It returns `None` exactly when none fits. | The contract covers the selected type. The widening envelope and its use by MIR remain open. |
| [Integer joins](numeric.rs) | R2 | `exact_common` returns the least integer range containing both domains when one exists. The wrapping order places `U64` above every integer. | The caller chooses between value preservation and wrapping. |
| [Record fields](records.rs) | R3 | Pairing matches names, optionality and mutability on equal-length records. Joining passes both field types to the table and rebuilds the record in left-field order. | The [type table](adapters.rs) supplies compatibility, recursive joins and interning. Completeness of pairing assumes distinct names on the right. |
| [Absence tests](absence.rs) | R2 | A branch retains exactly the admitted states consistent with its test. Strict tests group omitted values with `undefined`. Loose tests also include `null`. | MIR supplies the input states and the branch outcome. |

### Representation

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Array capacity](native.rs) | R2 | A request succeeds exactly when it fits a signed 32-bit offset after an 8-byte header and rounding to 1,024 bytes. Capacity covers the request and at least doubles when possible. | Slots occupy 8 or 16 bytes. The allocator supplies the memory. |
| [Dense arrays](../runtime/abi/src/layout/native.rs) | R2 | A known length or last index plus one qualifies exactly when 16-byte slots fit. Unknown extents fail. Overwrites keep the dense prefix, appends extend it by one, and gaps or `u32::MAX` require another path. | The frontend supplies bounds. The property store supplies the prefix and handles sparse writes. |
| [String length](native.rs) | R2 | `prefix + count × width` succeeds exactly through 1,073,741,823 bytes or 536,870,888 UTF-16 units. | Callers supply the spans, repetition count and unit. |
| [Variant selection](carrier.rs) | R2 | Selected cases must agree on the present type. The least carrier includes every required absence. Empty cases require `undefined`. | The caller supplies surviving tags, lawful equality and a finite iterator. |
| [Payload projection](carrier.rs) | R2 | Projection lists admitted tags in order and preserves whether each carries a payload. | The caller supplies the carrier and cases. |
| [Payload storage](carrier.rs) | R2 | A payload with a matching slot keeps its original case index, type and slot in declaration order. | Heap analysis supplies the slot map. Alias propagation and emitted dispatch have separate obligations. |
| [JSON field plans](record.rs) | R2 | Each source field in a successful plan maps to a target by name or tuple index. Every populated slot identifies its source and both types. | Target-only fields, conversions and recursive plans require separate checks. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | Schema admission requires every possible marker to have an allowed [serialized form](native.rs). Null survives. Undefined and omitted values yield omission in objects, null in arrays and no text at the root. | The caller supplies the position and marker sets. Codec execution and numeric conversion remain open. |
| [Marker decoding](native.rs) | R2 | Decoding recognizes a marker exactly when its tag or payload matches the representation’s encoding. | The encoding comes from `Absent::bits`. Memory access and generated tests remain outside the check. |

### Property observations

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Key overlap](property.rs) | R2 | Overlap accounts for shared text or symbol names and compatible index positions. Distinct concrete indices stay disjoint. Selector matching respects descriptor parts. | The [name adapter](adapters.rs) supplies interned spellings, decimal indices and numeric names. |
| [Direct reads](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | A direct read requires an exact data slot. A conflicting member, overlapping deletion or reconfiguration, prototype change, integrity constraint or reentry blocks it. | The slot index supplies every relevant candidate. |
| [Key projection](../crates/perry-frontend/src/engine/solve/property.rs) | R0 | An unresolved argument must cover every possible name. Concrete keys must retain their identity. | Installation and descriptor transfer both use `Property::unresolved` as their specification of the projected key. |
| [Indirect writes](property.rs) | R3 | A non-native write records its key for open receivers and for nonlocal receivers in boxed calls or constructors. A prototype write covers every key. A fresh entry announces its row. | The solver supplies the writer, origins and locality. The invocation adapter classifies calls. |
| [Installation lookup](property.rs) | R3 | A concrete lookup tests for an overlap in the shared or named row. A miss subscribes to both. Queries without a named bucket return true. | The change index starts valid and reader lists start sorted and unique. |
| [Wakeup after a miss](property.rs) | R3 | Recording a change of the same kind immediately after a miss makes the reader pending if the projected key overlaps the query. | Covers one lookup followed by one publication. The solver supplies the update history. |
| [Method probes](property.rs) | R3 | A match that preserves its origin takes priority over opaque matches. For a residual presence query with reentry and no match, an indirect installation determines the answer. | The contract uses `Selector::erases_origin` to classify matches. The solver supplies candidate rows, traverses prototypes and applies the answer. |
| [Runtime lookup](holder.rs) | R2 | A readable lookup selects the nearest own entry along the permitted chain. A byte view claiming the key stops inheritance. | [Heap reads](adapters.rs) supply ownership and a parent of strictly lower rank. Interpreting an explicit null prototype is part of the adapter. |

### Scheduling

A descriptor key pairs a part with a property. A row stores local keys and exports their projections. Projection keeps the part and maps argument properties to `Any`.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Fact addresses](subscriptions.rs) | R2 | Distinct facts select distinct rows. The kind and row index fit the table’s address space. | The host has 64-bit `usize`. |
| [Subscriptions](subscriptions.rs) | R3 | A read registers the current callback or body, including on an absent row. A projected read marks the current evaluation. Both return the previous delivery phase. | Rows start sorted and unique. The caller supplies the active site and fact. |
| [Phased delivery](subscriptions.rs) | R0 | A phased announcement must store the least join of the previous and incoming delivery phases. | Verus checks the [phase join](execution.rs) separately. The announcement contract leaves the resulting phase unconstrained. |
| [Notifications](subscriptions.rs) | R3 | An unphased announcement or a change in stored delivery makes all readers pending. Only the active reader stays subscribed. Its current projection triggers a cache clear. | The trigger compares the old and resulting phases. Cache equivalence across evaluations remains open. |
| [Reader waves](scheduling.rs) | R2 | Cancellation removes the reader from the live set. Draining returns every live reader once and empties the queue. | The queue starts with coherent marks. The contract covers membership, leaving wave order and callback execution to tests. |
| [Descriptor closure](transfer.rs) | R3 | From a closed graph, publishing a key or attaching a consumer produces the least closed extension, including cycles and late consumers. Readers of changed inventories become pending. | Rows have stable identities and the job stack starts empty. Closure requires every existing consumer to hold its source’s exports. |
| [Return demand](requirements.rs) | R3 | A declared integer width keeps the demand and queue unchanged. Otherwise a request takes the least join. Only strict growth adds a result job, and an existing job stays in place. | MIR supplies the signature and current demand. Delivery to return sites lies beyond the queue. |
| [Dependency routing](requirements.rs) | R2 | Operation revisits depend on the port, visible change, specialization and first-pass position. A change in the parameter-visible shape schedules the input argument. | [The verifier](verify.rs) models `ValueState` as two opaque facts and a demand. MIR constructs the dependencies and the before and after states. |

## Time complexity

For each source i, Qᵢ counts distinct exports and Dᵢ counts distinct consumers. Each export goes to each consumer, giving P = Σᵢ (Qᵢ × Dᵢ) deliveries. Across completed calls, ΔP counts newly enabled deliveries. A counts external calls to `publish`, including repeated inputs.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Descriptor reads](transfer.rs) | R3 | Export and consumer logs together incur ΔP indexed reads. | The [log adapter](adapters.rs) counts each read. Local-key reads fall outside this total. |
| [Descriptor offers](transfer.rs) | R3 | Local-key logs receive A + ΔP insertion attempts, including duplicates. | Export and consumer insertion attempts, reader fan-out and collection costs are separate. |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. The solver determines how often it presents that dependency. |

From empty rows, a constant bound on exports per source gives O(A + L) counted accesses for L distinct links. Context creation, imports and reactivation incur separate costs.

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Descriptor rows](transfer.rs) | R2 | Each row stores distinct local keys, Qᵢ distinct exports and Dᵢ distinct consumers. | The count covers log entries. Allocated capacity and peak scratch space remain open. |
| [Subscriptions](subscriptions.rs) | R2 | Each fact stores at most one entry per reader. | Insertion preserves an initially ordered, duplicate-free list. |
| [Reader queue](scheduling.rs) | R2 | Canceled entries never outnumber live readers after insert, cancel or drain. | The bound counts deque entries in a valid queue. Bitmap storage and retained capacity are separate. |
| [MIR queue](requirements.rs) | R2 | Each pending job occurs once. A pop removes the first job and releases its membership. | The initial membership set agrees with the queue. |

## Known violations

| Program | Level | Open obligation | Observed failure |
| --- | --- | --- | --- |
| [Accumulator](violations/accumulator.ts) | R0 | Storage selection must preserve the product when [integer coverage](numeric.rs) finds no fixed carrier. | The positive product wraps to a negative value. |
| [Destructuring](violations/destructuring.ts) | R0 | Array destructuring must use the installed iterator’s result type. | Iteration succeeds, then destructuring throws a `TypeError`. |

### Replay

[Replay](replay.py) checks verifier controls by default. `--execution` compiles each [program](violations/) in release mode and runs it in Wasmtime. Each program must finish successfully and match Node’s output byte for byte. Replay runs the integration controls even after a mismatch and exits nonzero if any case fails.

Use an isolated checkout in `nix develop`. Replay temporarily edits production files for each [mutation](controls.toml). Append control names or program stems such as `accumulator` to select cases.

```sh
nix shell .#verus -c python3 proofs/replay.py
python3 proofs/replay.py --execution
```

Verifier replay compares summary verdicts. Inspect the diagnostic to distinguish a violated obligation from resource exhaustion or an unrelated failure.

## Verification

Run the [Verus crate](verify.rs) from the repository root. It includes production Rust under `cfg(verus_keep_ghost)`. Cargo builds those operations without the annotations. [Trusted adapters](adapters.rs) model collections, binary search, compiler tables, calls and heap reads on a 64-bit host. [CI](../.github/workflows/ci.yml) supplies the [pinned verifier](verus.nix) through `nix shell .#verus -c`.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
