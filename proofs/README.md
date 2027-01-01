# Verification boundary

The compiler describes a value by three independent facts: its type, the object that it is and the machine format that holds it. Verus proves the decisions that create, join and use these facts, in the Rust that Cargo builds. Each row names the strongest claim for one group of decisions and where it stops.

R0 is a specification. R1 verifies a model. R2 verifies production Rust. R3 connects the producer of a fact to its consumer. R4 would cover the entire observable execution. No row claims R4.

The [harness](verify.rs) includes 38 compiler and runtime files. [Outside the proofs](#outside-the-proofs) lists the gaps.

## Types

| Decisions | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Contents](form.rs) | R1 | The kind of a type determines the values that it admits. A union admits what its members admit. The type of an object admits that object alone. | Descriptions, named types, variants, timers and WIT carriers admit values that no other type admits. |
| [Queries](form.rs) | R2 | The answer about a type holds for each value that it admits. A query for the class of a value declines only if the type hides it, as `Iterable` does. | The queries for absence and for conversion to text may answer too cautiously. |
| [Joins](joins.rs) and [unions](unions.rs) | R2 | The result admits every value of both sides without converting it. It adds none, except further numbers, regexes and thrown values, unless it is dynamic. Two primitive types get their [least common type](algebra.rs) if one exists. A slot that becomes dynamic boxes each object that it held. | Reducing a union makes it dynamic only if it has too many members. No law limits when a join does. Termination is not proved. |
| [Absence](fields.rs) and its [tests](absence.rs) | R2 | Adding `null`, `undefined` or omission keeps every value. Removing them reports exactly the states that were possible. A branch keeps the states that agree with its test. | MIR supplies the states and the outcome of the branch. |
| [Optional fields](records.rs) | R3 | Normalizing a field preserves its name, presence, mutability and possible reads. Only an optional field can move `undefined` out of its payload. The same rule applies when joining two records, including fields that occur on only one side. | The table interns the normalized slice unchanged. The runtime encoding of presence is outside this proof. |
| [Open record unions](records.rs) | R2 | A chosen member belongs to the union and imposes only constraints shared by every member. For any field check, it accepts exactly what the union accepts. Refusal requires a nonrecord, an empty union or a conflict with a shortest member. | Declared properties have distinct names. Extra fields are allowed. Replacing the union also requires an identity conversion. The solver’s check for 64-bit fields and the decoder’s field conversions are outside this law. |
| [Members](records.rs) and [items](unions.rs) | R2 | A read gives what each record holds under the name, and `undefined` for a record that lacks it. A write selects exactly the matching slots, including canonical tuple indices and the single dictionary slot. | The solver finds the prototypes and writes that can add a member. |
| [List queries](form.rs) and [element types](unions.rs) | R3 | The solver returns an element type exactly for arrays, tuples and sequences. It keeps an array’s slot type and covers every tuple position, preserving a single resolved slot. A dictionary has named keys and no list result. | The type table supplies the current layout and slots. A class check alone gives no native layout guarantee. Narrowing and decoder storage remain unchecked. |
| [Arguments](arguments.rs), [slots](slots.rs) and [locations](locations.rs) | R2 | A parameter admits every argument that can reach it, also after a spread. A write keeps what the slot admits, adds the new value and wakes the readers of the slot. | Generated code performs the check that admits a dynamic value. |

## Identity

| Decisions | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Objects](form.rs) | R2 | Two types of one object are the same type. Two objects become one by [joining their slots](joins.rs). | The object table decides which objects become one. |
| [Named receivers and thrown objects](algebra.rs) | R2 | A type names every object that a value is or carries. A throw keeps an object unless a dynamic reader can receive it. | A value that can be an object without a name has none. The solver supplies the readers. |
| [Function ids](function_ids.rs) | R2 | Each function id is given out once. | The passes request the ids. |
| [Property edits](property.rs) | R3 | Published edits wake affected readers. A point write changes only its own index and can leave gaps above zero. Each edit determines exactly which tuple lengths and typed dictionaries can keep their layout. Undeclared elements exclude every fixed width. Combining requirements intersects those choices. | HIR supplies keys. The solver resolves temporaries and receivers, checks local edits, and chooses the publication scope. Record fields and live guards have separate rules. |
| [Operators](algebra.rs) | R2 | The result type admits what each pair of operands can yield after both become primitives. An object can become any primitive. The result is text only if the operator adds, and a bigint only if both operands can be one. | Lowering selects the operation that computes the value. |
| [Variables](variables.rs) | R3 | Each [activation](dense.rs) gets fresh, consecutive slots. [Parameter initialization](../crates/perry-frontend/src/engine/solve/locations.rs) checks the owner, index and capacity and changes only the assigned slot. Module addresses are fixed. Nested functions select the declaring activation’s slot or the collapsed location. A read through an alias admits prior writes across type increases. | The solver assigns declarations, passes the lexical chain and collapsed location, and orders reads and writes. |
| [Loop variables](iterations.rs) | R2 | Each step sees the prescribed values, and the next iteration receives the final values for arbitrary body and test writes. Closures see fresh bindings. Updates requiring a statement run inside the iteration block. | The source stage detects captures and destructuring, and emits the steps. |
| [Functions in blocks](scopes.rs) | R2 | A function in a block is also a `var` exactly if a `var` could replace it and no parameter has its name. | The source stage lists the declarations between the block and its function. |

## Representation

| Decisions | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Number ranges](range.rs) | R2 | The range of a result contains the result of every pair of operands. One [law](law.rs) covers all operators: monotone operations take their extremes at the ends of the operands. Joins widen to the ends of integer types, and rounding opens ends beyond 2^53. A comparison is decided exactly if every pair of values decides it alike. | MIR states which values depend on themselves and which comparisons dominate an operation. |
| [Integer registers](range.rs) | R2 | An operation uses an integer register only if it returns the exact result there, or its low bits where only those are read. For a `number`, rounding and a negative zero rule this out. | MIR supplies the ranges, the preferred register and the bits that are read. |
| [Register choice](numeric.rs) for [held values](carriers.rs) | R2 | A register holds the whole range of its value. A cast yields the low bits of every value, and any integer if its operand can be `NaN`. Two integer types get their least common type if one exists. | MIR supplies ranges and demand. |
| [Lengths](slack.rs), [keys](keys.rs) and [array indices](index.rs) | R2 | An index stays below a length before an operation whenever the claim holds after it. Growth bounds preserve finite translations and non-increasing operations on nonnegative operands. A write stays within the elements exactly if dense storage can hold every index in its range. A key is an array index exactly if it is the decimal spelling of one. | MIR supplies the paths to a length. The runtime converts other keys to numbers. |
| [Dense storage](native.rs) | R2 | Capacity covers a request and at least doubles where possible. Every index of a dense array has a slot, and a string stays within its longest length. | The allocator supplies the memory. The property store handles sparse writes. |
| [Wide JSON integers](numeric.rs) | R2 | Given a sign and an exact magnitude, conversion succeeds exactly in the declared 64-bit range and returns the two’s complement bits. | Decimal scanning, storage of the token and Wasm decoding remain unchecked. Live numbers still require safe integers. |
| [JSON classes](native.rs) | R2 | The first token of a valid value and the parsed node give the same class. Only null has no union word among JSON values. | The lexer and graph reader supply matching tokens and tags. Optional values handle null. |
| [Union selection](native.rs) | R3 | The selector consumes the token, graph tag or native word header and finds the first matching member from a given position. That member and the remaining suffix preserve every possible readback. A unique match suffices on its own. | The descriptor lists all members. Each child accepts only its input class. Descriptor emission, member priority, the Wasm retry loop, caching and each child’s conversion remain unchecked. |
| [Union words](native.rs) | R3 | For a number, boolean or reference, reading a packed word recovers its class and payload. No two different members share a word, up to NaN equivalence. | The descriptor supplies the class and raw payload. Generated code quiets signaling NaNs from the host. Wasm dispatch and memory access remain unchecked. |
| [Numbers](native.rs) and [union layouts](storage.rs) | R2 | JSON converts negative zero to zero and nonfinite numbers to null. All objects in an unboxed union share one format. | The runtime supplies the number bits and MIR supplies the candidate layouts. |
| [Optional values](carrier.rs) | R2 | A carrier has room for each absence that can occur. Selected cases agree on the present type. Projection keeps each eligible tag paired with its actual payload type or its empty case. | The caller supplies the cases. |
| [Record projections](record.rs) | R3 | Copies use the matching name or tuple position and both field types. Missing fields are omitted if allowed. Only a boundary can supply null instead. With distinct names a refusal requires different tuple widths, an extra JSON source field or a required field missing from the source. | MIR supplies the record, field names, types and destination absence states in field order. The recursive conversions, loads and stores remain unchecked. |
| [JSON positions](sequence.rs) | R2 | Array storage preserves declared positions at every width. For exact widths, fixed slots agree on acceptance, length, presence and decoded values. A rest before a required suffix needs the input length to locate that suffix and reject holes in it. | SWC and HIR supply the bounds and types. Individual decoders must agree on each declared field before storage. MIR selection, descriptor construction, dynamic boxing and the Wasm loop remain unchecked. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R2 | Null survives serialization. Undefined is left out of objects and becomes null in arrays. | The codec that runs the plan is outside the proof. |
| [Structured clone](catalog.rs) | R2 | Only scalars may keep their identity. A native copy matches its carrier and an opaque carrier goes through the graph copier. | MIR supplies the carrier. The catalog pairs each view kind with its runtime operations. Source layout selection and the runtime copy are unchecked. |
| [Conversions](../crates/perry-mir/src/types/kinds/catalog.rs) and [helpers](implementations.rs) | R2 | An operation converts an operand itself only if the program cannot define how. All calls to a specialized helper link one function. | MIR supplies the kinds, the linker the calls. |

## Propagation

| Decisions | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Arguments and calls](effects.rs) | R3 | Receiver selection includes objects reached through a catch. Every edit carries the supplied value or parameter through one call binding. Substituting destinations, keys, values and phases gives exactly that binding’s caller hits. The type delivered for storage admits every such value and preserves a concrete type exactly. A point write to a named receiver fits any tuple containing that slot. A dynamic receiver still requires list storage. | HIR and the solver supply origins, keys, call targets and the fixed prefix before a variable spread. The solver supplies the canonical receiver and applies the type to the layout. |
| [Effect delivery](effects.rs) | R3 | A caller receives prior and later writes, except hits already covered. After 64 distinct writes the summary keeps unknown code and writes through supplied arguments. A new link accounts for both retained and summarized writes. | The solver supplies calls and writes and applies the reports to the heap. Termination is open. |
| [Subscriptions](subscriptions.rs) | R3 | Each fact lists a reader once. A reader outside the queue sees current facts after any sequence of reads, updates and restarts. Entering and resuming a nested reader preserve the lists and restore the saved site. | The driver announces each change, resets each restarted reader’s observations and resumes the matching site. |
| [MIR facts](requirements.rs) | R3 | A changed fact queues the operations that depend on it. Each job waits once in the queue. [Demand](carriers.rs) grows by [least joins](../runtime/abi/src/join.rs). | MIR builds the dependencies. |
| [Weak tables](ephemeron.rs) | R2 | A full table gets room for twice its live entries. | The collector clears dead entries. |

## Outside the proofs

- **Composition.** The rows hold one by one. No theorem connects the solver to MIR, MIR to WebAssembly or WebAssembly to the host.
- **Drivers.** The solver, the lowering and the code generator call the checked decisions. Verus does not see whether they call each one, or whether they use its answer.
- **Compile time.** Queues and subscriptions hold no duplicates. The number of visits and the size of generated code have no bound.
- **Accepted defects.** The default check skips [listed mutations](accepted.txt), including replacing `Carrier::select` with unconditional refusal.
- **Assumptions.** The proofs assume the contracts below and a 64-bit host.

## Assumptions

[One file](adapters.rs) holds every assumed contract. Verus rejects one anywhere else.

| Subject | Assumption |
| --- | --- |
| Type table | Entries never change, equal kinds share one type and equal spellings share one name. Interned unions are sorted and flat, and their property names are distinct. |
| Merged objects | After all merges, an object has one type and a merged type admits the same values as before. |
| Outgrown objects | The table boxes every type on its list of types that a dynamic slot took over. |
| Libraries | Sets, binary search, slices and float literals behave as documented. |

## Checks

```sh
scripts/check.sh proofs mutants
```

The first stage verifies the [harness](verify.rs) with the [pinned Verus](verus.nix). The second [injects defects](../scripts/mutate.py) into the checked files, which are [past bugs](defects.toml) and the mutants of cargo-mutants. Each named defect must fail a postcondition of the affected function or its designated consumer. A failed invariant, a timeout or an invalid mutant cannot satisfy this check. Generated survivors must appear in [accepted.txt](accepted.txt).

This checks one file:

```sh
nix shell --inputs-from . .#verus nixpkgs#{cargo,rustc,cargo-mutants,python3} -c \
  python3 scripts/mutate.py crates/perry-mir/src/ranges/slack.rs
```

`--accepted` checks only the listed mutations. It removes entries that disappeared or now fail a postcondition.
