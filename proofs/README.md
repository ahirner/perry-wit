# Compiler proofs

## Guarantees

### Correctness

#### Types and values

| Decision | [Level](#verification-boundary) | Guarantee |
| --- | --- | --- |
| [Type membership](form.rs) | R1 | A union admits exactly its members’ values. An object type identifies one object. |
| [Type queries](form.rs) | R2 | A reported class holds for every admitted value. Queries can miss a class hidden by the type. |
| [Joins](joins.rs) and [union reduction](unions.rs) | R2 | Joins retain every input value and prefer the primitive [least upper bound](algebra.rs) when one exists. Union reduction can widen to dynamic only past the member limit. |
| [Object identity](form.rs) | R2 | Merging two layouts of the same object joins corresponding slots. |
| [Operators](algebra.rs) | R2 | The result type covers every modeled primitive conversion. Only addition can yield text. |
| [Ranges](range.rs) | R2 | [Monotonicity](law.rs) justifies endpoint bounds. A comparison is constant exactly when all pairs in the supplied ranges agree. |
| [Integer operations](range.rs) | R2 | Specialization preserves the exact result or the demanded low bits. Rounding and observable negative zero rule out exact integer lowering. |
| [Registers](numeric.rs) and [carriers](carriers.rs) | R2 | The register covers the supplied range. Integer casts preserve the demanded low bits. |
| [Union words](native.rs) | R3 | Reading a packed word recovers its class and payload up to NaN equivalence. Host signaling NaNs must be quieted first. |
| [Numbers](native.rs) and [union layouts](storage.rs) | R2 | JSON maps negative zero to zero and nonfinite numbers to null. Unboxed objects in one union share a layout. |
| [Optional values](carrier.rs) | R2 | The carrier represents every admitted absence. If selection succeeds, the selected cases agree on the present type. |
| [Structured clone](catalog.rs) | R2 | Only scalars may retain identity. The selected copy method fits the carrier. Opaque values require a graph copy. |
| [Conversions](../crates/perry-mir/src/types/kinds/catalog.rs) | R2 | The native path requires a conversion the program cannot override. |
| [Function IDs](function_ids.rs) and [helper selection](implementations.rs) | R2 | Each issued ID is fresh. Calls to a specialized helper agree on one implementation. |

#### Property access

| Decision | [Level](#verification-boundary) | Guarantee |
| --- | --- | --- |
| [Absence](fields.rs) and [branch tests](absence.rs) | R2 | Adding absence preserves present values. Branches retain the states consistent with the test. |
| [Members](records.rs) and [items](unions.rs) | R2 | Reads include matching values and `undefined` for missing fields. Writes select exactly the matching slots, including tuple indices and dictionary entries. |
| [Optional fields](records.rs) | R3 | Normalization and joins preserve presence, mutability and possible reads. Only optional fields can move `undefined` out of the payload. |
| [List elements](unions.rs) | R3 | The [list query](form.rs) returns an element type exactly for arrays, tuples and sequences. It covers every position. |
| [Property edits](property.rs) | R3 | Published edits wake affected readers. Each edit restricts the allowed tuple widths and dictionary layouts. An undeclared element rules out fixed width. |
| [Receivers and throws](algebra.rs) | R2 | Receiver sets include carried objects. A throw keeps the object’s identity unless a dynamic reader can receive it. |
| [Lengths](slack.rs), [keys](keys.rs) and [indices](index.rs) | R2 | Backward bounds preserve index safety. A dense write requires room for every possible index. Array keys use canonical decimal spelling. |

#### JSON conversion

| Decision | [Level](#verification-boundary) | Guarantee |
| --- | --- | --- |
| [Input classes](native.rs) | R2 | The first token and the parsed node agree on the input class for valid JSON. |
| [Descriptor fields](schema.rs) | R3 | Rows preserve the field name, slot offset and absence flags. Optional fields and bare JSON allow omission. Boxing a required field keeps it required. |
| [Field and case lookup](schema.rs) | R3 | For distinct sorted keys and a consistent comparator, lookup returns the matching row exactly when present. Field lookup yields its stored slot or the table length on a miss. |
| [Scalar matches](choice.rs) | R3 | A match requires the declared input kind and any string literal. Accepted values fit the descriptor’s slot. A 64-bit conversion records the exact bits and signedness. |
| [Union selection](choice.rs) | R3 | Given correct input classes and member checks, the [selector](../runtime/json/src/choice.rs) rejects exactly when no member matches. A match needing no conversion always wins. Otherwise it minimizes any ranking consistent with conversion path order. |
| [Integer conversion paths](choice.rs) | R3 | For edits on the same input, the comparison finds the first differing key recursively and accounts for later conversions on both sides, regardless of key insertion order. |
| [Array elements](native.rs) | R2 | For a validated JSON node and a compatible slot, packing preserves the reference, scalar payload or null marker. |
| [Open record unions](records.rs) | R2 | With extra fields allowed, a selected record accepts exactly what the union accepts. Replacing the union also requires an identity conversion. |
| [Record projections](record.rs) | R3 | Copies match names or tuple indices and preserve both field types. A missing optional field may be omitted. Only a boundary may supply null for a missing field. |
| [Sequence headers](schema.rs) | R3 | Reading a projected array header recovers its declared width, required count and rest position. |
| [Sequence positions](sequence.rs) | R2 | For any element decoder, arrays select the declared slot at the actual length, including after a rest. Fixed slots agree at exact width. |
| [Tuple storage](unions.rs) and [slot joins](joins.rs) | R3 | Mixed slots that can hold objects use dynamic elements for computed reads and iteration. Joining fixed slots keeps a raw 64-bit integer’s type or uses dynamic storage. Converting a tuple of 64-bit integers to an array uses dynamic elements. |
| [Absence markers](sequence.rs) | R3 | An [absence-only descriptor](../runtime/abi/src/json/sequence.rs) preserves null, undefined and omission in every carrier with markers. |
| [Wide integers](numeric.rs) | R2 | An exact magnitude and sign convert to two’s complement bits precisely in the declared 64-bit range. Decimal parsing is outside this proof. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | MIR checks whether the target admits each [serialized absence](native.rs). Null survives. Undefined becomes null in arrays and disappears from objects. |

#### Bindings and calls

| Decision | [Level](#verification-boundary) | Guarantee |
| --- | --- | --- |
| [Arguments](arguments.rs), [slots](slots.rs) and [locations](locations.rs) | R2 | Given the prefix before a spread, parameters admit all arguments that can reach them. Writes preserve prior types and notify readers. |
| [Variable aliases](variables.rs) | R3 | Module addresses stay fixed. Nested functions read the declaring activation’s slot or its shared replacement. Reads admit earlier writes. |
| [Activations](dense.rs) | R3 | Each activation gets fresh slots. [Parameter initialization](../crates/perry-frontend/src/engine/solve/locations.rs) checks the owner, index and capacity and changes only the assigned slot. |
| [Loop variables](iterations.rs) | R2 | Each iteration preserves test and body writes and gives known captures fresh bindings. |
| [Block functions](scopes.rs) | R2 | A block function adds a `var` binding exactly when a replacement `var` is legal and no parameter has that name. |
| [Call effects](effects.rs) | R3 | One argument binding determines the receiver, key, value and phase of each edit, including through a catch. A dynamic receiver requires list storage. |

#### Scheduling

| Decision | [Level](#verification-boundary) | Guarantee |
| --- | --- | --- |
| [Effect delivery](effects.rs) | R3 | Callers receive earlier and later writes unless an existing effect covers them. |
| [Subscriptions](subscriptions.rs) | R3 | After announced changes and restarts, a reader outside the worklist has seen the current facts it read. Nested evaluation restores the saved site. |
| [MIR demand](requirements.rs) | R3 | Changes reach registered dependents. Unfixed demands grow by [least joins](../runtime/abi/src/join.rs). Ordinary jobs precede deferred calls. |
| [MIR revisits](requirements.rs) | R2 | A change can reschedule only dependent operations before the first-pass cursor. |

### Time complexity

#### Runtime

The [selector](choice.rs) requests at most one validation per union member. This excludes the cost of checking subtrees and comparing paths.

[Field and case lookup](../runtime/abi/src/layout/schema.rs) scans tables of up to 15 entries. For larger tables, at most half the entries remain after each miss. This bounds comparisons, excluding the cost of reading keys.

### Space complexity

#### Compiler

| Structure | [Level](#verification-boundary) | Bound |
| --- | --- | --- |
| [MIR queue](requirements.rs) | R2 | At most one entry per pending job across both queues. |
| [Effect summaries](effects.rs) | R2 | Each summary caps [distinct local writes](../crates/perry-frontend/src/engine/solve/effects.rs). The cap excludes reentry and writes through parameters or the receiver. |

#### Runtime

| Structure | [Level](#verification-boundary) | Bound |
| --- | --- | --- |
| [Dense arrays](native.rs) | R2 | The new capacity covers the request and at least doubles the previous capacity when representable. |
| [Weak tables](../runtime/abi/src/ephemeron.rs) | R2 | For `n ≤ usize::MAX / 8` live entries, the [bucket count](ephemeron.rs) is at least `2n` and either eight or below `4n`. |

## Checking the proofs

### Verification boundary

The [module model](model/README.md) has its own R1 proof root. Its
[law map](model/LAWS.md) identifies the separate obligations behind each
R2 and R3 guarantee.

The [Verus harness](verify.rs) checks selected Rust functions. Each level applies only to the claim in its row. The proofs stop before WebAssembly execution.

| Level | Scope |
| --- | --- |
| R0 | Specification only |
| R1 | Mathematical model |
| R2 | Executable Rust operation |
| R3 | A producer and the operation that consumes its result |
| R4 | Observable execution from source to host |

### Trusted dependencies

Verus trusts the [adapter contracts](adapters.rs). Callers must also supply complete inputs. For example, the subscription proof covers every announced change. A write the solver misses can still leave a reader with stale facts.

The JSON proofs assume valid descriptor addresses and consistent key order. They do not verify [aggregate traversal and validation](../runtime/json/src/choice/graph.rs), [array layout selection](../crates/perry-mir/src/views.rs) or the [Wasm decoder](../runtime/json/src/decode.wat).

### Running the checks

From the repository root, run [Verus](verus.nix) and the mutation tests together.

```sh
scripts/check.sh proofs mutants
```

### Mutation tests

[Mutation checks](../scripts/mutate.py) inject [named defects](defects.toml) and changes generated by [cargo-mutants](https://mutants.rs). Each named defect must break a postcondition of the operation or its designated consumer. A timeout or invalid mutant does not count. The default run skips [listed survivors](accepted.txt) and fails on newly accepted generated changes.

To restrict mutation checks to one file, pass its path.

```sh
nix shell --inputs-from . .#verus nixpkgs#{cargo,rustc,cargo-mutants,python3} -c \
  python3 scripts/mutate.py crates/perry-mir/src/ranges/slack.rs
```

`--accepted` rechecks listed changes and removes entries that disappeared or now break a postcondition.
