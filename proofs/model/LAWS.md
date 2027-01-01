# Production law coverage

The [module theorem](README.md) is R1. Each row below names an existing
[production guarantee](../README.md), the part the model supplies and
the obligation that still needs separate evidence. **Gap** means the
model has no rule for that behavior.

The owner identifies where to prove the remaining claim. **Semantics**
defines observable behavior. **Analysis** justifies computed facts.
**Refinement** connects executable decisions to the model. **Resources**
bounds work or space independently of the result.

Keep each production law until its replacement rules out every defect
the law excludes. For example, validating every union member twice can
preserve the chosen value while violating the [time bound](../README.md#time-complexity).

## [Values](../README.md#types-and-values)

| Law | Level | Owner | Model result | Remaining obligation |
| --- | --- | --- | --- | --- |
| Type queries | R2 | Analysis | Atomic predicates | Prove every positive class query includes all admitted values. |
| Joins and union reduction | R2 | Analysis | Exact union and least upper bound | Justify primitive joins, reductions and widening limits. |
| Object identity | R2 | Analysis | Cell identity | Join corresponding slots of the same object. |
| Operators | R2 | Semantics | Number and BigInt arithmetic | Account for primitive conversions, string addition and effectful coercion. |
| Ranges | R2 | Analysis | BigInt intervals, addition and guards | Prove endpoint bounds and constant comparisons for all range pairs. |
| Integer operations | R2 | Semantics | Exact and low-bit addition, rounding, signed zero | Transfer demand through the remaining operators. |
| Registers and carriers | R2 | Refinement | Unsigned 32-bit round trip for bounded BigInts | Connect register choice and every emitted cast to demand. |
| Union words | R3 | Refinement | Abstract word decoding | Recover packed tags and payloads under host NaN normalization. |
| Numbers and union layouts | R2 | Semantics | Floating classes and signed zero | Specify JSON number output and justify common unboxed layouts. |
| Optional values | R2 | Refinement | Logical presence | Encode all absences with a consistent payload type. |
| Structured clone | R2 | Refinement | Independent cells | Prove copy selection preserves graph sharing and fresh identities. |
| Conversions | R2 | Refinement | Numeric conversion | Establish that the native operation cannot be overridden. |
| Function IDs and helper selection | R2 | Refinement | [Function object identity](functions.rs) and closure code addresses | Relate compiler IDs and helper dispatch to code entries. Distinguish repeated creations at the same entry. |

## [Properties](../README.md#property-access)

| Law | Level | Owner | Model result | Remaining obligation |
| --- | --- | --- | --- | --- |
| Absence and branch tests | R2 | Semantics | Presence and exact predicate refinement | Relate branch approximations to absence tests. |
| Members and items | R2 | Semantics | Named lookup and tuple slots | Define missing reads, computed keys and dictionary writes. |
| Optional fields | R3 | Semantics | Optional versus required members | Preserve mutability and payloads through normalization and joins. |
| List elements | R3 | Semantics | Sequence membership by actual length | Cover all positions in the element query for every list kind. |
| Property edits | R3 | Refinement | Direct write provenance | Connect published edits to dependent readers and layout constraints. |
| Receivers and throws | R2 | Analysis | Cells and explicit throw continuations | Bound receiver sets and preserve escaping identities. |
| Lengths, keys and indices | R2 | Refinement | Tuple positions | Justify canonical keys, dense layout and index bounds. |

## [JSON](../README.md#json-conversion)

| Law | Level | Owner | Model result | Remaining obligation |
| --- | --- | --- | --- | --- |
| Input classes | R2 | Refinement | Preclassified numbers and single-field records | Relate lexical classes to parsed nodes. |
| Descriptor fields | R3 | Semantics | Field presence | Preserve requiredness through boxing and encode descriptor offsets. |
| Field and case lookup | R3 | Refinement | Field lookup and [variant payloads](examples/values.rs) | Connect sorted tables, case lookup and misses to logical lookup. |
| Scalar matches | R3 | Semantics | Fixed-width token acceptance | Cover literals, input kinds, signed payloads and slot compatibility. |
| Union selection | R3 | Semantics | Gap | Select a unique preferred interpretation among whole-document matches. |
| Integer conversion paths | R3 | Semantics | Gap | Order conversion paths independently of key insertion order. |
| Array elements | R2 | Refinement | Abstract numeric carriers | Verify packing of references, scalars and null markers. |
| Open record unions | R2 | Refinement | Open field constraints | Preserve both acceptance and conversion when replacing a union. |
| Record projections | R3 | Semantics | Projection by name or position | Specify cross-shape copies, omission and boundary-only null insertion. |
| Sequence headers | R3 | Refinement | Sequence shape | Recover width, required count and rest position from headers. |
| Sequence positions | R2 | Semantics | Prefix, optional slots, rest and suffix | Connect actual-length selection to the element decoder. |
| Tuple storage and slot joins | R3 | Refinement | Exact union and mixed numeric storage | Preserve wide elements on computed reads, iteration and array conversion. |
| Absence markers | R3 | Refinement | Absent, undefined and null | Prove every marker encoding preserves these distinctions. |
| Wide integers | R2 | Refinement | [Declared and dynamic id decoding](examples/replayed.rs) and integer round trips | Connect token magnitude and sign to concrete two’s complement bits. |
| JSON absence | R3 | Semantics | Logical presence | Specify object omission, array null substitution and target acceptance. |

## [Bindings](../README.md#bindings-and-calls)

| Law | Level | Owner | Model result | Remaining obligation |
| --- | --- | --- | --- | --- |
| Arguments, slots and locations | R2 | Analysis | Spread positions and typed writes | Cover every possible binding and notify readers after writes. |
| Variable aliases | R3 | Semantics | [Overlapping captures](allocation.rs) and retained handles across frame growth | Resolve lexical owners and prove inferred reads cover earlier writes. |
| Activations | R3 | Semantics | [Arbitrary frame widths and repeated calls at one site](examples/make_counter.rs) | Connect parameter initialization to slot ownership, bounds and capacity. |
| Loop variables | R2 | Semantics | Fresh captured cells | Transport test, body and update writes across iteration environments. |
| Block functions | R2 | Semantics | Lexical shadowing | Specify block function instantiation and parameter conflicts. |
| Call effects | R3 | Semantics | [Persistent signed zero and explicit handlers](examples/replayed.rs) | Substitute receivers, keys, values and phases through calls and catches. |

## [Scheduling](../README.md#scheduling)

| Law | Level | Owner | Model result | Remaining obligation |
| --- | --- | --- | --- | --- |
| Effect delivery | R3 | Analysis | [Write provenance](effects.rs) across calls | Deliver earlier and later interprocedural effects under subsumption. |
| Subscriptions | R3 | Analysis | Guard invalidation example | Prove dependency freshness and restoration after nested evaluation. |
| MIR demand | R3 | Analysis | Numeric observation demands | Prove least joins, dependent scheduling and queue priority. |
| MIR revisits | R2 | Analysis | Gap | Restrict incremental revisits to earlier dependents. |

## [Space bounds](../README.md#space-complexity)

| Law | Level | Owner | Model result | Remaining obligation |
| --- | --- | --- | --- | --- |
| MIR queue | R2 | Resources | Gap | Bound pending entries across both compiler queues. |
| Effect summaries | R2 | Resources | Gap | Bound retained local writes under the production exclusions. |
| Dense arrays | R2 | Resources | Gap | Prove capacity safety and geometric growth. |
| Weak tables | R2 | Resources | Gap | Bound bucket capacity relative to live entries. |
