# Compiler verification

## Verification boundary

| Status | Evidence |
| --- | --- |
| Proven | A current proof reaches the stated endpoint. |
| Modeled | A result holds in the [mathematical model](model/README.md). |
| Witnessed | A regression case exercises the named behavior. |
| Open | A required result still needs evidence. |
| Superseded | A replacement has made the old mechanism unnecessary. |

R1 describes mathematical results. R2 concerns an executable operation and
R3 connects a producer with its consumer. R4 would cover execution from
source through the host. A witness establishes a case, never the universal
claim. Work and space bounds need separate evidence.

| Endpoint | Status | Scope |
| --- | --- | --- |
| [Module histories](model/optimal.rs) | Modeled | An eligible connector preserves observable behavior for all legal histories. The [examples](model/examples.rs) exercise a storage connector. |
| [Structural specialization](model/structure.rs) | Modeled | Typed named projections agree with positional loads on K1 values. |
| [Translation validation](#translation-validation) | Proven | An accepted pair of extracted programs performs the same operations in the same order and returns the same K1 value for every admitted input. |
| [Frontend capture](refinement/extract/mod.rs) | Witnessed | The test harness checks actual compilations. The extraction boundary is unchecked Rust. |
| Production contracts in the old Verus root | Superseded | Retiring the harness also retires its trusted adapters and mutation baseline. |
| Whole compiler | Open | No source-to-host theorem. |

## Translation validation

The [executable validator](refinement/validator.rs) compares one source
function with one compiled function. Its theorem quantifies over every input
vector of the declared arity and over every possible behavior of the operations
that the functions perform. The verdict has three cases.

| Verdict | Meaning |
| --- | --- |
| Proven | The HIR is supported, the MIR is well formed, both return the same value for every input, and no execution performs an operation. |
| Proven except for operations | Both perform the same operations on the same operands in the same order, and both return the same value. The verdict lists the operations. |
| Rejected | The validator has no proof. The compilation can still be correct. |

A value includes the insertion order of each record. The order of its
physical slots is invisible.
For example, with `a = true` and `b = false`, projecting `left` from
`{ right: b, left: a }` returns `true`. Reading `right` instead preserves
the type and changes the answer. The [examples](refinement/examples.rs)
prove that the validator rejects it.

The fragment admits scalar parameters and literals, immutable local
bindings, closed records with distinct required fields, named projections,
shape-compatible ternaries, returning branches, arithmetic, comparisons and
direct calls. It excludes mutation of local state, closures, accessors, optional
fields, dynamic keys, exceptions and records as operands.

### Operations

An operation is a name applied to a record of scalar operands, such as `+` or
`call f`. Its answer is an unknown value that may depend on every earlier
operation. In `const x = f(n); const y = g(n); return x;` the validator
therefore rejects a compilation that swaps the calls, drops the call of `g` or
repeats the call of `f`. An operation in an arm happens only if control
reaches that arm.

Booleans and numeric literals have an [exact meaning](refinement/known.rs) under
comparison and truthiness, including NaN and signed zero. Both programs
may decide `2 < 3` at different times and still agree.

"Proven except for operations" assumes that an operation has the same meaning
in source and target. The assumption covers each listed name, for example that
the MIR instruction for `+` computes the JavaScript sum of its operands.

### Calls of specialized functions

A MIR symbol is only a display name. Lowering therefore returns the
[declaration](../crates/perry-frontend/src/lower/mod.rs) behind each symbol: the
ID of the source function and the source parameter that each MIR argument holds.
Both captures name a callee by this ID. A call of a symbol without a declaration
is unsupported.

The source gives each argument and answer its kind, and the target chooses how to
store it. In `function same<T>(x: T): T { return x; }` the parameter is opaque, even if
one specialization stores it as a Boolean and another as a record. A branch on a stored
Boolean tests the truth of the value, as the source does.

The compiler omits a parameter that the body never reads. Such an argument is still
evaluated, and it is no operand of the call.

The host passes the arguments of an export by position. An export therefore holds every
source parameter at its own position, and the [entry](refinement/target.rs) rejects an
export that omits or permutes one.

### Interpretation

The [source interpreter](refinement/source.rs) resolves lexical identities
and records both the name and insertion rank of each initializer.
The [target interpreter](refinement/target.rs) resolves actual SSA operands
in the current scope. At a branch exit it reads the outgoing argument before
discarding branch-local definitions. The join binds the selected value
to the block argument. Two returning arms select a result directly.

Both interpretations build [symbolic terms](refinement/trace.rs) in
evaluation order. A reference names an earlier term, so a change of receiver
is visible even when the layouts coincide.

The validator compares [normal forms](refinement/normal.rs). Every atom of
a value becomes a [decision tree](refinement/decision.rs) over the inputs and
answers that tests them in ascending order and omits redundant tests. Equal trees
denote the same function. Each operation
becomes a request with its operands and the tree of the condition that
reaches it. The compiler can therefore fold a condition, drop
an arm or remove an unused record, and the validator still accepts the
result. In `const on = true; return on ? a : b;` both sides normalize to `a`.
Keeping `b` instead fails validation. A tree can grow exponentially with
the number of inputs it depends on, as the parity of many flags does.
A join of two different records visits a part that they share once for
every path to it.

### Coverage

The [census](refinement/extract/census.rs) validates every function of the
[conformance programs](../crates/conformance/cases) and prints the number of
functions per verdict. CI fails if fewer functions validate or if the rejected functions
differ from the list in the census.

A specialization can decide an operation by a type that the source leaves open. For
`x ? 1 : 2` with a record `x` it returns 1 without a test. The validator has no type
facts about arguments and rejects this. The list contains one such function.

### Obligations

| Obligation | Status | Endpoint |
| --- | --- | --- |
| P0 Admission | Proven | [`admit`](refinement/source.rs) uses only the source view, and every function that it admits is supported. |
| P1 Source typing | Proven | [`type_safety`](refinement/source.rs) gives the returned K1 shape for every admitted input. |
| P2 Target well-formedness | Proven | [SSA interpretation](refinement/target.rs) checks fresh definitions, dominance, labels, edge and return types, and block arguments for structured acyclic control flow. |
| P3 Environments | Proven | [Binding lookup](refinement/env.rs) resolves source and target identities independently. The [entry](refinement/target.rs) binds each MIR argument to the source parameter that it holds. |
| P4 Allocation | Proven | [`initializer` and `operand`](refinement/correspondence.rs) give the value and insertion rank behind every source name and every physical slot. |
| P5 Projection | Proven | [Layout checks](refinement/layout.rs) use the receiver's declaration. MIR projects by name, and [K1 projection](model/structure.rs) gives the shape of the result. |
| P6 Structural expressions | Proven | [`preservation`](refinement/trace.rs) covers nested records and both choices at each typed join. |
| P7 Soundness | Proven | A pair that [`validate`](refinement/validator.rs) accepts agrees on every input in every [world](refinement/trace.rs), and its verdict lists every operation that an execution performs. |
| P8 Executable validation | Proven | Verus checks termination of the executable decision procedure. [Compilation witnesses](refinement/extract/mod.rs) and random programs exercise the fragment. |
| P9 Bounded work | Open | [Admission](refinement/types.rs) visits every operation once and compares types by index. Normalization stops at a fixed budget, and its verdict distinguishes an exhausted budget from a rejection. |
| P10 Production capture | Witnessed | The [test module](../crates/perry-frontend/src/lower/tests.rs) invokes the validator before specialization and after slot promotion. |
| Universal compiler admissibility | Witnessed | The validator accepts [2,000 random programs](../tests/support/random_records.rs), and their components [agree with Node](../tests/integration/command_test/random_records.rs) on every input. A proof for all admitted programs is open. |

### Extraction assumptions

The [standalone Verus root](refinement/verify.rs) imports K1 directly.
The compiler has no dependency on Verus or on the model. The guarantee
starts at the [plain data](refinement/data.rs) supplied to the validator.
The following reads and transport steps are outside the proof.

* [HIR capture](refinement/extract/hir.rs) reads the source export,
  parameter annotations, binding IDs and expression order from
  `perry_input::prepare`. It recognizes Perry's generated literal
  constructors by their field assignments. It names each operation after
  its JavaScript operator or the ID of its callee. The reference collector of
  Perry's HIR tells which parameters a body reads.
* [MIR capture](refinement/extract/mir.rs) reads the exported symbol,
  signatures, identities, layouts, attributes, operands, block arguments
  and successors after `build_module` and Pliron `mem2reg`. It reads the
  declaration behind each symbol from the result of `build_module`. The traversal
  must preserve all operations and distinct identities. The validator
  checks the serialized block order against the edges.
* The [target interpreter](refinement/target.rs) gives each MIR operation its
  meaning. A `{}` without a record layout is an open object without
  properties. Instructions that can throw or convert a value are unsupported.
* Both captures erase the representation of a value. Numbers, strings, BigInts, JSON
  values, the empty type and optional forms of these all have the sort `Opaque`.
  `JsonBoxOp`, which boxes a value as JSON, and `WrapOp`, which makes a value optional,
  are the identity. The validator therefore cannot detect a value that the compiler
  stores or reads in the wrong representation.
* The [wire format](refinement/wire.rs) must transmit the views and
  return the correct decision. The witness harness checks round trips.
  The [mutations](refinement/extract/mutants.rs) exercise both live Pliron
  edits and changes to extracted programs. [Negative controls](refinement/check.py)
  challenge the proof, the witness and a scratch copy of record lowering.

The theorem assumes no solver result, field selection or correspondence
between a source expression and an emitted instruction. It ends before
later MIR optimizations, code generation, runtime and host execution.

## Production obligations

These 49 former R2 and R3 claims and the two runtime time bounds have lost
their production proofs. The R1 column records the modeled part. Every
full production obligation remains open, including the ones with executable
[defect witnesses](#defect-audit). The [syntax map](model/COVERAGE.md)
accounts separately for HIR and MIR coverage.

### Types and values

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Type queries | R2 | Atomic predicates | A reported class holds for every admitted value. Queries can miss a class hidden by the type. | Open |
| Joins and union reduction | R2 | Exact union and least upper bound | Joins retain every input value and prefer the primitive least upper bound when one exists. Union reduction can widen to dynamic only past the member limit. | Open |
| Object identity | R2 | Cell identity | Merging two layouts of the same object joins corresponding slots. | Open |
| Operators | R2 | Number and BigInt arithmetic | The result type covers every modeled primitive conversion. Only addition can yield text. | Witnessed D25 |
| Ranges | R2 | BigInt intervals, addition and guards | Monotonicity justifies endpoint bounds. A comparison is constant exactly when all pairs in the supplied ranges agree. | Witnessed D16, D18 |
| Integer operations | R2 | Exact and low-bit addition, rounding, signed zero | Specialization preserves the exact result or the demanded low bits. Rounding and observable negative zero rule out exact integer lowering. | Witnessed D11, D19 |
| Registers and carriers | R2 | Unsigned 32-bit round trip for bounded BigInts | The register covers the supplied range. Integer casts preserve the demanded low bits. | Witnessed D09, D10, D17 |
| Union words | R3 | Abstract word decoding | Reading a packed word recovers its class and payload up to NaN equivalence. Host signaling NaNs must be quieted first. | Open |
| Numbers and union layouts | R2 | Floating classes and signed zero | JSON maps negative zero to zero and nonfinite numbers to null. Unboxed objects in one union share a layout. | Open |
| Optional values | R2 | Logical presence | The carrier represents every admitted absence. If selection succeeds, the selected cases agree on the present type. | Open |
| Structured clone | R2 | Independent cells | Only scalars may retain identity. The selected copy method fits the carrier. Opaque values require a graph copy. | Witnessed D26 |
| Conversions | R2 | Numeric conversion | The native path requires a conversion the program cannot override. | Open |
| Function IDs and helper selection | R2 | [Function object identity](model/functions.rs) and closure code addresses | Each issued ID is fresh. Calls to a specialized helper agree on one implementation. | Open |

### Property access

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Absence and branch tests | R2 | Presence and exact predicate refinement | Adding absence preserves present values. Branches retain the states consistent with the test. | Witnessed D24 |
| Members and items | R2 | Named lookup and tuple slots | Reads include matching values and `undefined` for missing fields. Writes select exactly the matching slots, including tuple indices and dictionary entries. | Witnessed D06 |
| Optional fields | R3 | Optional versus required members | Normalization and joins preserve presence, mutability and possible reads. Only optional fields can move `undefined` out of the payload. | Open |
| List elements | R3 | Sequence membership by actual length | The list query returns an element type exactly for arrays, tuples and sequences. It covers every position. | Open |
| Property edits | R3 | Direct write provenance | Published edits wake affected readers. Each edit restricts the allowed tuple widths and dictionary layouts. An undeclared element rules out fixed width. | Witnessed D05, D28, D30 |
| Receivers and throws | R2 | Cells and explicit throw continuations | Receiver sets include carried objects. A throw keeps the object’s identity unless a dynamic reader can receive it. | Open |
| Lengths, keys and indices | R2 | Tuple positions | Backward bounds preserve index safety. A dense write requires room for every possible index. Array keys use canonical decimal spelling. | Witnessed D15 |

### JSON conversion

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Input classes | R2 | Preclassified numbers and single-field records | The first token and the parsed node agree on the input class for valid JSON. | Open |
| Descriptor fields | R3 | Field presence | Rows preserve the field name, slot offset and absence flags. Optional fields and bare JSON allow omission. Boxing a required field keeps it required. | Open |
| Field and case lookup | R3 | Field lookup and [variant payloads](model/examples/values.rs) | For distinct sorted keys and a consistent comparator, lookup returns the matching row exactly when present. Field lookup yields its stored slot or the table length on a miss. | Open |
| Scalar matches | R3 | Fixed-width token acceptance | A match requires the declared input kind and any string literal. Accepted values fit the descriptor’s slot. A 64-bit conversion records the exact bits and signedness. | Open |
| Union selection | R3 | — | Given correct input classes and member checks, the selector rejects exactly when no member matches. A match needing no conversion always wins. Otherwise it minimizes any ranking consistent with conversion path order. | Witnessed D12 |
| Integer conversion paths | R3 | — | For edits on the same input, the comparison finds the first differing key recursively and accounts for later conversions on both sides, regardless of key insertion order. | Witnessed D13 |
| Array elements | R2 | Abstract numeric carriers | For a validated JSON node and a compatible slot, packing preserves the reference, scalar payload or null marker. | Witnessed D14 |
| Open record unions | R2 | Open field constraints | With extra fields allowed, a selected record accepts exactly what the union accepts. Replacing the union also requires an identity conversion. | Open |
| Record projections | R3 | Projection by name or position | Copies match names or tuple indices and preserve both field types. A missing optional field may be omitted. Only a boundary may supply null for a missing field. | Open |
| Sequence headers | R3 | Sequence shape | Reading a projected array header recovers its declared width, required count and rest position. | Open |
| Sequence positions | R2 | Prefix, optional slots, rest and suffix | For any element decoder, arrays select the declared slot at the actual length, including after a rest. Fixed slots agree at exact width. | Open |
| Tuple storage and slot joins | R3 | Exact union and mixed numeric storage | Mixed slots that can hold objects use dynamic elements for computed reads and iteration. Joining fixed slots keeps a raw 64-bit integer’s type or uses dynamic storage. Converting a tuple of 64-bit integers to an array uses dynamic elements. | Witnessed D32 |
| Absence markers | R3 | Absent, undefined and null | An absence-only descriptor preserves null, undefined and omission in every carrier with markers. | Witnessed D31 |
| Wide integers | R2 | [Declared and dynamic id decoding](model/examples/replayed.rs) and integer round trips | An exact magnitude and sign convert to two’s complement bits precisely in the declared 64-bit range. Decimal parsing is outside this proof. | Open |
| JSON absence | R3 | Logical presence | MIR checks whether the target admits each serialized absence. Null survives. Undefined becomes null in arrays and disappears from objects. | Open |

### Bindings and calls

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Arguments, slots and locations | R2 | Spread positions and typed writes | Given the prefix before a spread, parameters admit all arguments that can reach them. Writes preserve prior types and notify readers. | Witnessed D08 |
| Variable aliases | R3 | [Overlapping captures](model/allocation.rs) and retained handles across frame growth | Module addresses stay fixed. Nested functions read the declaring activation’s slot or its shared replacement. Reads admit earlier writes. | Witnessed D23 |
| Activations | R3 | [Arbitrary frame widths and repeated calls at one site](model/examples/make_counter.rs) | Each activation gets fresh slots. Parameter initialization checks the owner, index and capacity and changes only the assigned slot. | Open |
| Loop variables | R2 | Fresh captured cells | Each iteration preserves test and body writes and gives known captures fresh bindings. | Witnessed D20–22 |
| Block functions | R2 | Lexical shadowing | A block function adds a `var` binding exactly when a replacement `var` is legal and no parameter has that name. | Witnessed D01 |
| Call effects | R3 | [Persistent signed zero and explicit handlers](model/examples/replayed.rs) | One argument binding determines the receiver, key, value and phase of each edit, including through a catch. A dynamic receiver requires list storage. | Witnessed D02, D27, D29 |

### Scheduling

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Effect delivery | R3 | [Write provenance](model/effects.rs) across calls | Callers receive earlier and later writes unless an existing effect covers them. | Open |
| Subscriptions | R3 | Guard invalidation example | After announced changes and restarts, a reader outside the worklist has seen the current facts it read. Nested evaluation restores the saved site. | Open |
| MIR demand | R3 | Numeric observation demands | Changes reach registered dependents. Unfixed demands grow by least joins. Ordinary jobs precede deferred calls. | Open |
| MIR revisits | R2 | — | A change can reschedule only dependent operations before the first-pass cursor. | Open |

### Space complexity

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| MIR queue | R2 | — | At most one entry per pending job across both queues. | Open |
| Effect summaries | R2 | — | Each summary caps distinct local writes. The cap excludes reentry and writes through parameters or the receiver. | Open |
| Dense arrays | R2 | — | The new capacity covers the request and at least doubles the previous capacity when representable. | Witnessed D15 |
| Weak tables | R2 | — | For `n ≤ usize::MAX / 8` live entries, the bucket count is at least `2n` and either eight or below `4n`. | Open |

### Time complexity

| Decision | Status | Production obligation |
| --- | --- | --- |
| [JSON selection](../runtime/json/src/choice/graph.rs) | Open | At most one validation per union member, excluding subtree and path comparisons. |
| [Field and case lookup](../runtime/abi/src/layout/schema.rs) | Open | Scan at most 15 rows or halve the remaining search interval on each miss, excluding key reads. |

## Defect audit

[The catalog](defects.toml) preserves the original defects, edits and
historical revisions. IDs below follow file order. A witnessed defect has
an executable regression case. The general production invariant remains
open even when a test catches the defect.

| ID | Status | Behavior and evidence |
| --- | --- | --- |
| D01 | Witnessed | [Block function](../crates/perry-input/src/source/scopes.rs) replacement conflicts with a parameter, ordinary `var` does not. |
| D02 | Witnessed | [`nullable_property_guards_follow_control_flow`](../crates/perry-frontend/src/lower/tests.rs) keeps a guard valid until a delayed write can run. |
| D03 | Open | Callers must receive a growing callee summary across re-evaluation. |
| D04 | Open | [`Call::actual`](../crates/perry-frontend/src/engine/solve/effects.rs) uses `UNKNOWN` beyond the known arguments of a spread call. A witness must distinguish writes to existing objects from writes to fresh ones there. |
| D05 | Witnessed | [`property_reads_preserve_identity_effects_and_absence`](../tests/integration/object_test.rs) catches a missing notification when a key receives its first edit. |
| D06 | Witnessed | [`properties_outside_a_layout_reach_the_host`](../tests/integration/component_test/mod.rs) and [`normalize_json_copy_rewrites_parse_stringify_and_preserves_edge_cases`](../tests/integration/optimization_test/json_copy.rs) observe properties outside the declared layout. |
| D07 | Open | Restoring the active reader after a nested announcement requires a subscription invariant. |
| D08, D24 | Witnessed | [`an_unwritten_reference_can_be_absent_and_a_dynamic_write_can_replace_it`](../crates/perry-frontend/src/engine/mod.rs) exercises absence and object slot widening. |
| D09–10, D17 | Witnessed | [Carrier joins and casts](../crates/perry-mir/src/facts/carriers.rs) retain the original wide literal and account for NaN. [Bitwise operands](../tests/integration/optimization_test/integers.rs) exercise the Wasm result. |
| D11, D16 | Witnessed | [Rounding precedes low-bit observation](../runtime/abi/tests/layout.rs) for an inexact integer product. |
| D12 | Witnessed | [`wide_integers_cross_boundaries_and_helpers`](../tests/integration/optimization_test/integers.rs) prefers a number to a conversion in both member orders. |
| D13 | Witnessed | [Nested conversion paths](../runtime/json/src/choice.rs) compare a sibling after a common prefix. |
| D14–15, D18–19, D31 | Witnessed | [ABI layout tests](../runtime/abi/tests/layout.rs) distinguish payloads from node addresses, lengths from indices, a boundary comparison from a constant, mask bounds and Boolean null markers. |
| D20–22 | Witnessed | [`loop_let_boxes_nullable_functions_typeof_and_wide_objects`](../tests/integration/command_test/inference.rs) captures body writes and generator iterations with a destructuring update. |
| D23 | Witnessed | [`callable_instances_preserve_arguments_identity_captures_and_exceptions`](../tests/integration/command_test/inference.rs) reads an enclosing activation. |
| D25 | Witnessed | [`operators_convert_objects_to_any_primitive`](../tests/integration/command_test/inference.rs) returns a BigInt from `valueOf`. |
| D26 | Witnessed | [`structured_clone_shares_storage_only_within_the_copy`](../tests/integration/collection_test.rs) writes through a direct `ArrayBuffer` clone and observes the original buffer unchanged. |
| D27 | Witnessed | [`caught_writes_reach_the_thrown_object`](../tests/integration/command_test/inference.rs) preserves the value written through a caught alias of a thrown object. |
| D28 | Witnessed | [`tuple_guards_survive_writes_to_other_indexes`](../tests/integration/component_test/mod.rs) preserves an unrelated element. |
| D29 | Witnessed | [`every_write_to_a_tuple_reaches_its_typed_view`](../tests/integration/collection_test.rs) exercises indirect writes. |
| D30 | Witnessed | [`every_write_to_a_tuple_reaches_its_typed_view`](../tests/integration/collection_test.rs) and [`tuple_guards_survive_writes_to_other_indexes`](../tests/integration/component_test/mod.rs) catch a write that widens an unrelated tuple slot. |
| D32 | Witnessed | [`typed_stringify_keeps_undeclared_members_and_mutations`](../tests/integration/json_read_test.rs) decodes different record shapes in a fixed tuple and after a rest. |
