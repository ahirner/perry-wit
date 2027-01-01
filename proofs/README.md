# Compiler guarantees

Each guarantee names the decision Verus checks and the facts its caller must supply. The level applies to that claim alone.

| Level | Scope |
| --- | --- |
| R0 | A specification states the expected behavior. |
| R1 | A proof establishes it for a model. |
| R2 | A proof checks the executable Rust operation. |
| R3 | A proof connects a producer's result to the operation that consumes it. |
| R4 | A proof covers the observable execution from source to host. |

The [harness](verify.rs) checks selected Rust bodies. The proofs stop at the stated boundaries. Compiler orchestration, emitted WebAssembly and host execution remain open.

## Correctness

### Trusted contracts

The proofs assume a 64-bit host and the [adapter contracts](adapters.rs).

- The type table keeps interned entries stable. Equal kinds share a type and equal spellings share a name. Unions are flat and sorted. Record fields have distinct names.
- Merged objects have one canonical type. Canonicalization preserves admitted values. The table boxes objects whose slots become dynamic.
- Set operations, binary search, slice access and floating-point literals satisfy their adapter specifications.

### Representation

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Type membership](form.rs) | R1 | A union admits exactly the values of its members. An object type identifies one object. | The model treats named types, descriptions, variants, timers and WIT carriers as distinct. |
| [Type queries](form.rs) | R2 | A reported class holds for every admitted value. Absence and text conversion can be conservative. | The type can hide the value class, as `Iterable` does. |
| [Joins](joins.rs) and [union reduction](unions.rs) | R2 | Joins preserve all input values. A nondynamic result adds at most numbers, regular expressions and thrown values. A primitive [least upper bound](algebra.rs) wins when it exists. Reduction can choose dynamic storage only past the member limit. | General joins may widen to dynamic. Recursive termination is open. |
| [Object identity](form.rs) | R2 | Types for the same object agree. A merge joins the corresponding slots. | The object table chooses which identities to merge. |
| [Operators](algebra.rs) | R2 | The result type covers every modeled primitive conversion of the operands. Only addition can yield text. A bigint result requires two possible bigint operands. | Lowering chooses the operation. |
| [Ranges](range.rs) | R2 | Result ranges cover every operand pair. [Monotonicity](law.rs) justifies endpoint bounds. A comparison is constant exactly when all pairs agree. | MIR supplies operand ranges, recursive dependencies and dominating comparisons. |
| [Integer operations](range.rs) | R2 | A specialized operation preserves the exact result or the demanded low bits. Rounding and observable negative zero preclude exact integer lowering. | MIR supplies the ranges and the observed bits. |
| [Registers](numeric.rs) and [carriers](carriers.rs) | R2 | The selected register covers the range. Integer casts preserve the low bits. A possible `NaN` allows any integer. | MIR supplies range and demand. |
| [Union words](native.rs) | R3 | Reading a packed word recovers its class and payload up to NaN equivalence. | The descriptor supplies the class and bits. Codegen quiets signaling NaNs. Wasm loads and dispatch remain unchecked. |
| [Numbers](native.rs) and [union layouts](storage.rs) | R2 | JSON maps negative zero to zero and nonfinite numbers to null. Unboxed objects in a union share a format. | The runtime supplies number bits. MIR supplies candidate layouts. |
| [Optional values](carrier.rs) | R2 | The carrier represents every admitted absence. Eligible tags retain their payload types or empty cases. Selected cases agree on the present type. | The caller supplies the cases. A selection can decline. |
| [Structured clone](catalog.rs) | R2 | Only scalars can retain identity. A native copy matches its carrier. Opaque values use the graph copier. | MIR supplies the carrier and the catalog supplies view operations. Layout selection and the runtime copy remain unchecked. |
| [Conversions](../crates/perry-mir/src/types/kinds/catalog.rs) | R2 | Native conversion requires an operand whose conversion the program cannot override. | MIR supplies the operand kind. |
| [Function IDs](function_ids.rs) and [helper selection](implementations.rs) | R2 | Each issued ID is fresh. Calls to a specialized helper agree on one implementation. | Passes request IDs and the linker supplies calls. |

### Property observations

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Absence](fields.rs) and [branch tests](absence.rs) | R2 | Adding absence preserves present values. Removing it reports the possible absent states. A branch retains the states consistent with its test. | MIR supplies states and test outcomes. |
| [Members](records.rs) and [items](unions.rs) | R2 | Reads include matching values and `undefined` for missing fields. Writes select exactly the matching slots, including tuple indices and the dictionary slot. | The solver discovers prototypes and writes. |
| [Optional fields](records.rs) | R3 | Normalization and record joins preserve names, presence, mutability and possible reads. Only optional fields can move `undefined` out of the payload. | The table interns the normalized slice unchanged. Runtime presence encoding remains unchecked. |
| [List elements](unions.rs) | R3 | A [list query](form.rs) yields an element type exactly for arrays, tuples and sequences. It preserves an array or single resolved slot and covers every tuple position. | The table supplies layouts. Narrowing and storage selection remain unchecked. |
| [Property edits](property.rs) | R3 | Published edits wake affected readers. A point write changes one index and can leave gaps. Combining edits intersects the admissible tuple widths and dictionary layouts. Undeclared elements exclude fixed widths. | HIR supplies keys. The solver resolves receivers, checks local edits and decides which edits to publish. Guards and record fields have separate rules. |
| [Receivers and throws](algebra.rs) | R2 | Named receivers include carried objects. A throw keeps an object's identity unless a dynamic reader can receive it. | The solver supplies the readers. Some types hide object names. |
| [Lengths](slack.rs), [keys](keys.rs) and [indices](index.rs) | R2 | Backward bounds preserve index safety across finite translations and non-increasing operations on nonnegative operands. A dense write requires room for every possible index. Array keys use canonical decimal spelling. | MIR supplies length dependencies. The runtime converts other keys. |

### JSON conversion

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Input classes](native.rs) | R2 | The first token and parsed node of a valid value agree on its class. Only null lacks a JSON union word. | The lexer and graph reader supply matching tokens and tags. Optional carriers handle null. |
| [Union candidates](native.rs) | R3 | From a token, tag or word header, the selector finds the first matching head in the suffix. That candidate and the rest of the suffix preserve every possible readback. A unique match suffices. | Descriptors list all members. Children accept only their input class. Priority, retries, caching, descriptor emission and child conversions remain unchecked. |
| [Open record unions](records.rs) | R2 | A chosen member imposes only constraints shared by all members and accepts exactly what the union accepts. Refusal requires a nonrecord, an empty union or a conflict with a shortest member. | Names are distinct and extra fields allowed. Replacing the union also requires an identity conversion. The solver's wide-integer check and decoder conversions remain unchecked. |
| [Record projections](record.rs) | R3 | Copies match names or tuple indices and keep both field types. Absent fields can be omitted. Only a boundary may supply null instead. With distinct names, refusal requires a width mismatch, an extra JSON field or a missing required field. | MIR supplies field contracts in order. Recursive conversions, loads and stores remain unchecked. |
| [Sequence positions](sequence.rs) | R2 | Array storage keeps the declared positions at every length. At exact width fixed slots agree on acceptance, length, presence and values. Locating a required suffix after a rest uses the actual length. | SWC and HIR supply bounds and types. Individual decoders agree before storage. Layout selection, boxing, descriptor emission and the Wasm loop remain unchecked. |
| [Wide integers](numeric.rs) | R2 | Conversion accepts an exact signed magnitude precisely in the declared 64-bit range and returns its two's complement bits. | Decimal scanning, token storage and Wasm decoding remain unchecked. Live numbers require safe integers. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | MIR checks whether the target admits every [serialized absence](native.rs). Null survives. Undefined becomes null in arrays and disappears from objects. | The caller supplies the position and target states. The codec remains unchecked. |

### Binding

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Arguments](arguments.rs), [slots](slots.rs) and [locations](locations.rs) | R2 | Parameters admit the arguments that can reach them across spreads. Writes preserve previous values, include the new value and notify readers. | The solver supplies the argument prefix. Generated code checks dynamic values. |
| [Variable aliases](variables.rs) | R3 | Module addresses stay fixed. Nested functions select the declaring activation's slot or its collapsed location. Alias reads admit earlier writes as types grow. | The solver supplies declarations, the lexical chain, collapsed locations and write order. |
| [Activations](dense.rs) | R3 | Each activation gets fresh consecutive slots. [Parameter initialization](../crates/perry-frontend/src/engine/solve/locations.rs) checks owner, index and capacity and changes only the assigned slot. | The solver assigns declarations and supplies the arguments. |
| [Loop variables](iterations.rs) | R2 | Each step sees the prescribed values, including test and body writes. Closures get fresh bindings. Statement updates run inside the iteration block. | The source stage discovers captures and destructuring and emits the steps. |
| [Block functions](scopes.rs) | R2 | A block function also introduces a `var` binding exactly when a replacement `var` would be legal and no parameter has that name. | The source stage supplies intervening declarations. |
| [Call effects](effects.rs) | R3 | One binding substitutes each edit's receiver, key, value and phase, including receivers reached through a catch. The storage type covers those values and preserves concrete types. A named point write fits any tuple containing its index. A dynamic receiver requires list storage. | HIR and the solver supply origins, keys, targets, canonical receivers and the prefix before a variable spread. The solver applies the layout. |

### Scheduling

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Effect delivery](effects.rs) | R3 | Linking accounts for retained and summarized writes. Callers receive prior and later writes unless an existing effect covers them. | The solver supplies calls and writes and applies the reports. Termination remains open. |
| [Subscriptions](subscriptions.rs) | R3 | A reader outside the worklist has seen current facts after reads, updates and restarts. Nested evaluation preserves subscriptions and restores the saved site. | The driver announces changes and resets restarted readers and resumes the matching site. |
| [MIR demand](requirements.rs) | R3 | Changes reach dependent operations. Unfixed [demands](carriers.rs) grow by [least joins](../runtime/abi/src/join.rs). Ordinary jobs run before deferred calls. | MIR supplies dependencies, fixed domains and the first-pass cursor. |

## Time complexity

For one [MIR dependency](requirements.rs) (R2), a change can add an operation revisit only if the operation precedes the first-pass cursor and the edge observes that change. A pending operation cannot acquire another queue entry. The number of notifications, repeated visits and total compilation time remain open.

## Space complexity

| Structure | Level | Bound | Scope |
| --- | --- | --- | --- |
| [MIR queue](requirements.rs) | R2 | Each outstanding job occupies one entry across the ordinary and deferred queues. Popping releases its membership. | Logical entries in a queue whose membership set agrees with both lists. |
| [Effect summaries](effects.rs) | R2 | Beyond the [distinct-write limit](../crates/perry-frontend/src/engine/solve/effects.rs), additional entries describe reentry or writes through parameters and the receiver. | This limits precise local writes. It leaves the total summary length open. |
| [Dense arrays](native.rs) | R2 | Capacity covers a request and at least doubles where possible. Each dense index has a slot. String lengths fit the selected units. | The allocator supplies storage. Sparse writes use the property store. |
| [Weak tables](../runtime/abi/src/ephemeron.rs) | R2 | For `n` live entries, the [bucket count](ephemeron.rs) is at least `2n` and either eight or below `4n`. | The collector supplies the live count within the allocator's range. |

[Subscriptions](subscriptions.rs) track reader membership. Their ordering invariant permits equal entries. Retained capacity, scratch memory and generated code size remain open.

## Mutations

[Mutation checks](../scripts/mutate.py) inject [named defects](defects.toml) and changes generated by [cargo-mutants](https://mutants.rs). Each named defect must break a postcondition of the affected operation or its designated consumer. An invalid mutant, failed invariant or timeout cannot satisfy that check. The default run skips [listed survivors](accepted.txt) and fails on newly accepted generated changes.

## Verification

Run the [pinned Verus](verus.nix) harness and mutation checks from the repository root.

```sh
scripts/check.sh proofs mutants
```

To restrict mutation checks to one file, pass its path.

```sh
nix shell --inputs-from . .#verus nixpkgs#{cargo,rustc,cargo-mutants,python3} -c \
  python3 scripts/mutate.py crates/perry-mir/src/ranges/slack.rs
```

`--accepted` rechecks listed changes and removes entries that disappeared or now break a postcondition.
