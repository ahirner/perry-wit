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
| [Value words](native.rs) and [union layouts](storage.rs) | R2 | A packed word identifies its member up to NaN equivalence. An untagged reference preserves the address. Unboxed objects in a union share a format. JSON maps negative zero to zero and nonfinite numbers to null. | Generated code quiets signaling NaNs from the host. |
| [Optional values](carrier.rs) | R2 | The carrier represents every admitted absence. Selected cases agree on the present type. | The caller supplies the cases. A selection can decline. |
| [Conversions](../crates/perry-mir/src/types/kinds/catalog.rs) | R2 | Native conversion requires an operand whose conversion the program cannot override. | MIR supplies the operand kind. |
| [Function IDs](function_ids.rs) and [helper selection](implementations.rs) | R2 | Each issued ID is fresh. Calls to a specialized helper agree on one implementation. | Passes request IDs and the linker supplies calls. |

### Property observations

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Absence](fields.rs) and [branch tests](absence.rs) | R2 | Adding absence preserves present values. Removing it reports the possible absent states. A branch retains the states consistent with its test. | MIR supplies states and test outcomes. |
| [Members](records.rs) and [items](unions.rs) | R2 | Reads include each matching value and `undefined` for missing fields. Writes cover every matching slot. | The solver discovers prototypes and writes. |
| [Property edits](property.rs) | R3 | Published edits wake readers whose observations can change. Layout requirements cover the resulting object. | The solver identifies receivers and classifies writes. |
| [Receivers and throws](algebra.rs) | R2 | Named receivers include carried objects. A throw keeps an object's identity unless a dynamic reader can receive it. | The solver supplies the readers. Some types hide object names. |
| [Lengths](slack.rs), [keys](keys.rs) and [indices](index.rs) | R2 | Backward bounds preserve index safety. A dense write requires room for every possible index. Array keys use canonical decimal spelling. | MIR supplies length dependencies. The runtime converts other keys. |
| [JSON fields](record.rs) | R2 | Successful projections match names or tuple positions and preserve both field types. | The caller supplies field lists. The codec executes the projection. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | MIR checks whether the target admits every [serialized absence](native.rs). Null survives. Undefined becomes null in arrays and disappears from objects. | The caller supplies the position and target states. The codec remains unchecked. |

### Binding

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Arguments](arguments.rs), [slots](slots.rs) and [locations](locations.rs) | R2 | Parameters admit the arguments that can reach them across spreads. Writes preserve previous values, include the new value and notify readers. | The solver supplies the argument prefix. Generated code checks dynamic values. |
| [Variables](variables.rs) | R3 | Nested functions share a variable's location in one activation. Reads admit prior writes and can include `undefined` before initialization. | The solver supplies the enclosing activation and write order. |
| [Loop variables](iterations.rs) | R2 | Each step observes the specified values. An iteration gets a fresh binding where a capture can distinguish it. | The source stage discovers captures and emits the steps. |
| [Block functions](scopes.rs) | R2 | A block function also introduces a `var` binding exactly when a replacement `var` would be legal and no parameter has that name. | The source stage supplies intervening declarations. |

### Scheduling

| Decision | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Call effects](effects.rs) | R3 | A caller receives effects whether the call or write arrives first. Parameter writes follow the argument binding. Writes to fresh callee objects stay local. | The solver supplies calls and writes. Termination is open. |
| [Subscriptions](subscriptions.rs) | R3 | After any modeled history of reads, announcements and restarts, a reader outside the worklist has seen the current facts it read. | The driver announces changes and resets a reader's observations on restart. |
| [MIR demand](requirements.rs) | R3 | Changes reach dependent operations. Unfixed demands grow by [least joins](../runtime/abi/src/join.rs). Ordinary jobs run before deferred calls. | MIR supplies dependencies, fixed domains and the first-pass cursor. |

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

[Mutation checks](../scripts/mutate.py) inject [named defects](defects.toml) and changes generated by [cargo-mutants](https://mutants.rs). The default run skips [listed survivors](accepted.txt) and fails on newly accepted changes.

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

`--accepted` rechecks the listed changes and updates the list.
