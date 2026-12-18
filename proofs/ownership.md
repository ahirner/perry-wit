# Semantic ownership

Each row names the production decision shared by the listed consumers. [Refinement levels](README.md#refinement) apply to individual claims. Execution evidence covers the indicated adapters.

| Decision | Owner | Consumers | Evidence boundary |
| --- | --- | --- | --- |
| Callable alternatives | [TypeTable::functions](../crates/perry-frontend/src/engine/types/functions.rs) | Function-set tests, dispatch, tagged unions, callable lowering | Execution covers capture checks, identities and representation. |
| Absence union | [Absence::join](../crates/perry-mir/src/attrs/absence.rs) | Optional types, presence, field layout | [Absence](absence.rs) covers the join. Pliron supplies type handles. |
| Absence inclusion | [Monotone::is_subset_of](../runtime/abi/src/join.rs) | Views, layouts, absence partitioning | [Least joins](laws.rs) justify inclusion. Callers select the states. |
| Literal widening | [Form::widened](../crates/perry-frontend/src/engine/types/idx/form.rs) | Literal and storage normalization, boolean joins, alternative coverage | [Widening](numbers.rs) fixes the primitive carrier. The table supplies the form. Storage normalization has execution coverage. |
| Numeric inclusion | [algebra::accepts](../crates/perry-frontend/src/engine/types/algebra.rs) | Context checks, widened alternatives via `covers` | [Inclusion](lattice.rs) covers canonical numbers. Callers choose the context. |
| Exact integer carrier | [ValueFacts::joined_domain](../crates/perry-mir/src/facts/value.rs) | Comparison domains, forward merges | [Carrier selection](carriers.rs) uses operand facts. MIR classifies constants. |
| Numeric fallback | [Fact::needs_numeric](../crates/perry-mir/src/facts/carriers.rs) | Arithmetic, call arguments, value layouts, result layouts | [Carrier policy](carriers.rs) takes the availability of an exact alternative as input. |
| Projected payload | [Projection](../crates/perry-mir/src/facts/rewrite.rs) | Scalar eligibility, layout specialization, lossless verification | [MIR tests](../crates/perry-mir/src/tests/facts.rs) degrade field and optional results. Pliron supplies the operations and layouts. |
| Lossless MIR type | [is_lossless_type](../crates/perry-mir/src/facts/rewrite.rs) | Comparison operands, lossless verification | [Execution](../tests/integration/optimization_test/integers.rs) covers exact integers and their rounded neighbors. |
| Match metadata | [Named properties](../runtime/strings/src/regex.rs) | Array reads, alias writes, deletion, inherited reads | Execution covers construction and ordinary property routing. |
| Getter effects on a known callee | [SiteResolution::requires_member_read](../crates/perry-frontend/src/engine/solve/ir.rs) | Method calls, discarded function operands including forwarded calls | [Execution](../tests/integration/object_test.rs) checks that both forms run the getter before invoking the selected function. |
| Entry presence | [Memory::stored_entry](../runtime/std/src/json/properties/read.rs) | Own entries, error fields | [Entry lookup](lookup.rs) distinguishes tombstones from present values. The heap supplies tags. |
| Entry value | [Memory::read](../runtime/std/src/json/properties/read.rs) | Own reads, inherited reads, data and getter dispatch | [Dispatch](lookup.rs) selects the receiver and accessor. Execution covers invocation. |
| Job membership | [Worklist::insert](../crates/perry-mir/src/worklist.rs) | Frontend waves, MIR jobs | [Worklist](worklist.rs) checks admission against the marks adapter. |
| Array inheritance | [Memory::lookup_holder](../runtime/std/src/json/properties/read.rs) | Ordinary reads, missing array elements through `read` | [Traversal](lookup.rs) checks the barrier. Execution covers entry from the array path. |
| Array presence | [array_slot](../runtime/std/src/json.rs) | Built-in properties, own elements | Execution covers lengths, holes and wrapped slots. |
| Native view access | [own_element](../runtime/std/src/json/view.rs) | Numeric names, indexed elements | Execution covers view kind, extent and element conversion. |
| Interval hull | [Interval::hull](../runtime/abi/src/layout/numeric.rs) | Array lengths and SSA values via `Range::join`, carrier selection | [Ranges](carriers.rs) assume legal bounds. Conversion and widening have separate contracts. |
| Unresolved keys | [Property::unresolved](../crates/perry-frontend/src/engine/solve/property.rs) | Argument substitution, transferred slots, projected reads, inventory exports | [Key import](property.rs) covers fallback. Callers supply bindings. |
| Overlapping writes | [Selection::project](../crates/perry-frontend/src/engine/solve/origins/slots.rs) | Projected values and field layout | [Slot selection](slots.rs) covers matching rows and their dependencies. Callers choose the target and whether to track the active evaluation. |
| Caller properties | [Object::accepts_caller_properties](../crates/perry-frontend/src/engine/solve/origins/slots.rs) | Deferred member reads, presence tests, inspection requests, demand connections | [Inspection](seeds.rs) establishes notification for the first request. Execution covers call substitution and read grouping. |
| Reader identity | [Point::reader](../crates/perry-frontend/src/engine/solve/events.rs) | Write notifications, active subscriptions | [Subscriptions](subscriptions.rs) distinguishes the invocation from its enclosing body. The caller supplies the active point. |
| Effect timing | [Delivery::threshold](../crates/perry-frontend/src/narrowing/execution.rs) | Callback and write imports via `can_change`, resumed reads | [Timing](execution.rs) relates delivery to execution. Callers report suspension. |
| Integral doubles | [NumericConstant::integral](../crates/perry-mir/src/attrs.rs) | Scalar folding, range classification, literals | Execution covers floating-point classification and signed zero. |
| Consecutive doubles | [Interval::within](../runtime/abi/src/layout/numeric.rs) | Scalar folding, range checks, fixed integer domains | [Range checks](carriers.rs) use the inclusive binary64 band. Execution covers scalar folding. |
| Wrapping width | [Join for Option](../runtime/abi/src/join.rs) | MIR arithmetic, wrapping domains, runtime arithmetic | [Lifted joins](laws.rs) cover width choice. Execution covers remainder handling. |
| Index bounds | [prove_bounds](../crates/perry-mir/src/ranges.rs) | Dense arrays, attached byte views | Execution covers minimum length, detachment and dominance. |
