# Verification

`verify.rs` includes production files with `include!`, so Verus checks the bodies Cargo compiles. Contracts sit on those bodies behind `cfg(verus_keep_ghost)`. Cargo never sees them.

```sh
nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
nix shell .#verus -c python3 proofs/replay.py [CONTROL ...]
nix develop -c python3 proofs/replay.py --execution [CONTROL ...]
```

`--cfg ignore_work` and `--cfg ignore_space` remove the work and storage obligations and keep the rest.

## Laws

| Family | Bodies | Law |
| --- | --- | --- |
| Property resolution | `solve/property.rs`, `solve/subscriptions.rs`, `properties/holder.rs` | A probe returns `Known`, `Opaque` or nothing exactly as the visible rows and recorded installations determine, and subscribes its reader to every row that could change the answer. Recording an installation queues every reader whose probe it can change. At run time, the holder is the nearest object on the prototype chain that owns the key, or none if a byte view claims it first. |
| Propagation | `inventory/transfer.rs`, `solve/subscriptions.rs`, `solve/scheduling.rs`, `facts/requirements.rs`, `join.rs` | After `publish` or `subscribe`, no linked consumer lacks an exported key, and the result is contained in every model closed under the same links. Each key crosses each link once. An announcement queues all readers and keeps only the active one. A demand grows to the least upper bound, and its job is queued exactly when it grows. The solver's queue delivers each pending reader once per wave and holds at most one canceled entry per live one. |
| Inclusion | `types/records.rs`, `layout/numeric.rs`, `layout/native.rs`, `attrs/absence.rs`, `narrowing/execution.rs` | Joins of intervals, widths, demands, absence states and delivery phases are least upper bounds. A record join pairs fields by name and joins each pair. A capacity fits a signed offset after the 8-byte header and rounding to 1,024 bytes. An unknown extent is never dense. |
| Representation | `optional/carrier.rs`, `json_copy/record.rs`, `layout/native.rs` | A payload keeps its case position. A JSON field copy reads the source field with the target's name and leaves unmatched targets empty. Fields serialize undefined as omitted and null as null. |

Property resolution and propagation compose through `subscribe` and `announce`. Their premise, sorted and distinct readers, is established by `insert_reader`.

## Trust

`adapters.rs` is the only trusted module. It states contracts for `IndexSet` logs, `BitSet`, `binary_search`, hash sets, 64-bit `usize`, name interning, decimal property names, `TypeTable` lookups and the runtime's heap reads. Three of these carry compiler semantics:

- `TypeTable::join` returns the join of its arguments. The record law only names that result, so `algebra::merge` remains unproved.
- `prototype` returns an object of lower rank, which excludes cyclic chains. `setPrototypeOf` enforces this. The contract does not state that an explicit null link ends the chain, so `null-link-defaults` verifies.
- `Invocation` reports which calls run natively or through a boxed function.

`value` in `verify.rs` replaces `ValueState` with two opaque facts and a demand.

## Outside the proofs

The solver loop, the walk over recorded prototype links, the construction of a `Writer`, the application of a probe's result, contextual argument types, demand delivery to return sites, payload aliases and layout planning have no contract. A defect there can satisfy every law above. Each control with `obligation = "execution"` places a defect in one of them and names an integration test that rejects it.

The transfer law bounds logical entries and accesses, not allocated capacity. Vectors keep the capacity of their longest queue.

## Known violations

Both programs behave the same on `1c9f5411`. Neither is repaired here.

| Program | Node | Compiled |
| --- | --- | --- |
| `accumulator.ts` | `36472996377170790000 2` | `-420491770248316800 2` |
| `destructuring.ts` | `7`, `7` | `7`, then a `TypeError` |

```sh
perry-wit violations/accumulator.ts --wit ../wit -o accumulator.wasm && wasmtime -W component-model-async=y accumulator.wasm
```

`accumulator.ts` breaks inclusion. `Interval::include` returns `None` only when no integer type contains the exact interval, and `accumulator_has_no_register` checks this for the product. `ProgramFacts` then selects the 64-bit type from `Integer::unconstrained`, which discards that result. The bitwise operation in the last line matters because one integer constraint enables specialized contexts for the whole program. Without it the output is correct.

`destructuring.ts` breaks property resolution. `for...of` probes the array for an installed iterator. For `[first] = items`, member evaluation in `solve/members.rs` infers the type of the iterator's item and then returns the element type, and `solve/origins/values.rs` skips the probe if the base may be an array. The runtime calls the installed method, and its result does not decode as an element. An installed method that writes to the array's fields fails in the same way.

## Controls

Each entry in `controls.toml` replaces one fragment of a production file. `replay.py` requires the verifier to reject it. Without work obligations, the work controls must verify and all others fail. The same holds for space. `origin` names the archived mutation that a control adapts to the current representation.

Three archived mutations have no direct counterpart. Transfer returns no scratch buffer, so `retain-inactive` became `duplicate-reader`. Return sites are plain reads, so `reload` became `request-ignores-advance`. Exports are a separate log, so forwarding raw keys from an input is a type-correct edit only in `offer`, where it breaks the export law instead of the work bound.

## Held-out defects

Twelve defects and 18 programs were written against `1c9f5411` by a separate agent and stayed sealed until the laws at `0174d4f8` were final. The defects were replayed on those laws before any revision.

| Outcome | Defects |
| --- | --- |
| Rejected with the expected obligation | `wildcard-without-part`, `pairing-ignores-optional`, `extent-assumes-word-slots`, `latest-absence-wins`, `undeclared-field-skipped` |
| Rejected as semantic, expected as work | `sweep-counts-next-as-seen` |
| Verified, existing tests fail | `canceled-pinned-by-live` (one unit test), `null-link-defaults` (at least 15 tests do not terminate) |
| Verified, all tests pass | `chain-first-link`, `payload-slots-compacted`, `iterator-receiver-unexposed`, `retired-transfers-survive` |

The programs behave as on `1c9f5411`. Thirteen match Node, one throws because the parsed JSON does not match its declared type, and four are rejected at compile time.

After disclosure:

- The queue law was added and rejects `canceled-pinned-by-live`. The law for `revisit` now separates redundant visits from lost ones.
- One test row each was added for `chain-first-link` and `payload-slots-compacted`. The proofs still do not cover either decision.
- No program is known that observes `iterator-receiver-unexposed` or `retired-transfers-survive`. An opaque iterator method requires a receiver that is already exposed. The second needs an instance that is retired and becomes reachable again with unchanged inputs.

`origin = "held-out"` marks the disclosed defects in the corpus.
