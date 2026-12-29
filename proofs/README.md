# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests, mutations and measurements provide separate evidence.

## Open connections

The closed graph supplies typed instructions. The pliron writer handles direct calls and closures with a unique target, scalar arithmetic, assignments, conditionals, loops, module slots, native indexed arrays and data fields of record literals.

| Path | Open work |
| --- | --- |
| `Program::seed` | Bind resource methods and destructors. Prove the witness traversal selects the intended entry template. |
| `Input::project` | Cover calls with several possible targets, captures of receivers, descriptors, coercion effects, remaining control flow and implicit effects. Connect each HIR site to its symbolic register and effect. |
| Dynamic inputs | Supply explicit conservative observations when the HIR leaves an operand open. A missing register is an internal error. |
| Layout selection | Cover classes and captured environments, and implement runtime guards. |
| WIT exports | Prove type projection and the correspondence between declarations and root contracts. The driver enforces the canonical ABI. |
| [Emission](../crates/perry-frontend/src/engine/solve/emit/mod.rs) | Complete exception handling, dynamic conversions, heap operations, closures, variable arguments and guarded recursion. Pliron operation construction lies outside Verus. |

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Stored projections](law.rs) | R1 | Two members of sets that contain only projected values are equal when their projections agree. | Each domain supplies its projection. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, widths, demand and their optional forms. |
| [Integer coverage](numeric.rs) | R2 | Coverage selects the narrowest fitting 8, 16, 32 or 64-bit integer, preferring unsigned for nonnegative intervals. It returns `None` exactly when none fits. The envelope is the largest interval that stays inside every integer range containing the input. | The use of the envelope by MIR widening remains open. |
| [Integer joins](numeric.rs) | R2 | `exact_common` returns the least integer range containing both domains when one exists. The wrapping order places `U64` above every integer. | The caller chooses between value preservation and wrapping. |
| [Value order](domain.rs) | R2 | A bound orders the value class and an optional literal or layout refinement. The least join keeps precisely the shared refinements. A property read preserves null and converts missing to undefined. Explicit widening covers all previous values. | The caller supplies the growth signal and the input bounds. |
| [Alternatives](unions.rs) | R3 | `TypeTable::union` produces exactly the union of all input sets. Empty rows contribute no alternatives. Inclusion checks every source alternative against a covering destination. | Raw type and list interning, ordering in binary search and single-element slices use [storage contracts](adapters.rs). Structural subtyping of distinct record identities is outside this check. |
| [Common bound](values.rs) | R3 | [Observation](kind.rs) classifies each stored type, retaining the literal or layout ID. Folding the alternatives yields the least common bound. An integer double must fit i32 and preserve the sign of zero. | The classifier takes the stored kind and its ID. It does not resolve source names or authorize arithmetic rewrites. |
| [Record fields](records.rs) | R3 | For supplied closed shapes, `merge_records` includes every key once. Each key retains its possible values, omissions and read-only constraints. Following a finite path through its alternatives reaches exactly the leaves reachable from the original rows, even on a cyclic graph. | The selector supplies closed record alternatives. Field and type IDs must refer to immutable entries. Generating field loads remains open. |
| [Closed cases](representation.rs) | R3 | Every live field is required. Distinct string labels use `tag` and `val`. `ok: true` selects `value` and `ok: false` selects `error`. A case encodes exactly the payload of its source row. | Given the interned shape and the static or fresh identity of its functions. WIT projection, construction and runtime validation remain open. |
| [Union representation](choice.rs) | R3 | `TypeTable::decide` takes the least bound of normalized arms. Each present scalar selects its pliron type handle. Each missing state survives. Mixed scalar and record values retain each scalar tag and merge all record fields. Functions use the dynamic handle. The allocation instruction carries the target. Closed variants retain distinct labels. Widening to unknown selects general storage. | The graph supplies normalized alternatives. Pliron supplies canonical register handles. The constructor law covers composite operands. Operation emission remains open. |
| [Boundary policy](choice.rs) | R3 | Empty guest observations stay pending. A direct guest use requires a covering arm for every alternative. A guarded use retains its requested type. Every WIT request selects validation against the declared type. | Root contracts supply the requested WIT view. HIR requests select access for frame registers. Emitting guards and runtime validation remains open. |
| [Absence tests](absence.rs) | R2 | A branch retains exactly the admitted states consistent with its test. Strict tests group omitted values with `undefined`. Loose tests also include `null`. | MIR supplies the input states and the branch outcome. |

### Representation

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Lexical projection](lexical.rs) | R3 | A read returns a value register separate from the writable binding. A read immediately after an unshared store uses its operand. A module binding connects each activation to one declaration ID in the directions its uses require. A call invalidates a cached module read. Prefix and postfix select different results. Each capture pairs the parent and child registers in declaration order. Both directions use the same private key. Only an observed rebinding adds a write back. A loop head shares one generation ID across its declarations. | Assumes allocated binding slots, distinct local IDs below `u32::MAX`, correct SWC scope, the capture list, right operands and block and call boundaries. Traversal and pliron construction remain open. |
| [Guarded indices](agenda.rs) | R3 | For a per-iteration counter, any number of unit updates followed by a successful bounded test gives an array index. The [producer](lexical.rs) excludes reassignments and observers. Each bound in a closed solution contributes the corresponding computed accesses, including a general key for late unknown bounds. | Assumes the visitor supplied the matching declaration, comparator, body events and update. Assumes valid index literals, lengths within `u32` and exact unit steps in that range. Applies to a read in the guarded block. |
| [Binding histories](bindings.rs) | R2 | A binding records the observers in order, distinguishes reads from writes and treats a later initializer visible to an observer as a write. Repeating an initializer on a function-scoped variable also counts. | The visitor supplies declaration events, lexical flags and the enclosing loop for a standalone counter update. |
| [Capture lifetimes](bindings.rs) | R3 | [Closed containment](index.rs) propagates exposure from returns, exceptions and outside values through objects and their fields. Each binding in the supplied summaries gets a mode for its defining frame. The first register names its allocation only when the closed observations identify a unique object. Frame storage requires every observer to be local. Deferring a shared environment until return requires that no other exposure can reach an observer. New facts invalidate both decisions. | The visitor supplies initialization, repetition and exposure sites. Values written across frame boundaries may outlive their writers. Opaque code and suspension still need coverage. |
| [Binding operations](capture.rs) | R3 | Each mode preserves reads, assignment, initialization and promotion. Entering the matching loop or following its back edge transfers the current value to a fresh generation without changing earlier ones. A premature read or assignment raises an exception. All aliases switch together and other bindings retain their locations and values. | Requires fresh storage for the successor generation, distinct locations for different dynamic bindings, a common directory for aliases, initialized immutable snapshots and complete exposure sites. The [emitter](../crates/perry-frontend/src/engine/solve/emit/closures.rs) shares a location across direct closures and carries the current value at loop edges. A closure created before the declaration needs a location on scope entry. The visitor supplies entry and initializer positions. Pliron storage operations and the transition at escape remain outside the proof. |
| [Member addressing](root.rs) | R3 | The present carrier determines the available keys. Optional receivers require a presence check before access. Mixed tags disallow direct offsets. | The layout builder supplies the handle. The writer emits the check. |
| [Record construction](projection.rs) | R3 | The ordered operands supply exactly the writes to the new allocation. A named read of a field absent or optional at construction includes `undefined` in every [closed solution](agenda.rs), even after a later write. | Assumes the supplied field names and values. Computed keys, prototype lookup and accessors need separate evidence. |
| [Array construction](projection.rs) | R3 | For any prefix and operand values, a bound edit determines the entire suffix. A hole adds an absent position. Iteration reads the source elements. Spread visits each position, including holes as present undefined. Indexed writes through aliases include possible gaps on that list in every closed iteration. The [instruction](root.rs) keeps the action and both slots. | The visitor supplies the source operand and calls the projector in evaluation order. The proof covers what the instruction specifies. Iterator execution and abrupt completion remain open. |
| [Allocation readback](issue.rs) | R3 | For each allocation the instruction retains its destination and payload, including the function target and capture mode. Both native and dynamic representations preserve array classification and the observable `typeof` after erasure, using the [runtime tag table](../runtime/abi/src/json/tags.rs). | Assumes the supplied source kind, raw pliron constructors and runtime tag writes implement the instruction. Environment contents, identity across optimizations and garbage collection are separate obligations. |
| [Call outcomes](issue.rs) | R3 | For any return value or exception, the bound frame and result handle deliver the original outcome. A guest receives a promise, including a promise that can only reject. The adapter forwards its settlement. A callee with no successful outcome has no normal continuation after a synchronous call or a forward. | Assumes accurate async flags, an exhaustive return domain and pliron’s promise interner. Raw call, forward and unreachable instructions, the scheduler and exception transport remain outside Verus. |
| [64-bit WIT output](wide.rs) | R3 | [Lowering](../crates/perry-codegen/src/boundary/wide.rs) sends the original mathematical integer exactly when it lies in the declared signed or unsigned range. This covers register transfers and heap bigints of any length. Other values trap or fail the type check. | The ABI supplies the MIR representation and target integer. Assumes normalized heap limbs and the [pliron primitives](../crates/perry-codegen/src/boundary/integers.rs) for loads, comparison, select, sign, disjunction and conditional traps. |
| [Wire conversion](conversion.rs) | R3 | An [output projection](movement.rs) retains the source operand and target handle. For any finite traversal of supported wire shapes, conversion succeeds exactly on valid inputs. Reading back preserves scalar payloads, case labels, lengths and each child in wire order. An outer return can supply the success payload directly. A nested result requires a boolean status. Only the active payload is checked. An invalid child rejects the whole result. | Applies to `WitResultOp`. The raw pliron constructors, descriptor encoding, tag and key reads, allocation, slot writes and exception delivery are trusted. A graph field read supplies data without invoking a getter. The descriptor identifies result cases in name order. Scalar ABI rules and exception delivery are separate. |
| [Instruction order](issue.rs) | R3 | The same call binding supplies the argument positions, spread offsets and return slot for propagation and emission. Each call uses the selected frames and their own handle tables. Reading the stream advances one position, preserves operands and control transfers and selects the corresponding call target or member command. Only the matching loop head carries its bindings on entry and before the update. | Requires a well-formed summary with one marker per call in source order. The visitor places control edges. The writer constructs pliron blocks outside Verus. |
| [Member instructions](root.rs) | R3 | A read uses its bound base. A write uses its bound receiver and value. Reflective operations keep the target and receiver. A reflective write or deletion binds its own status register. Direct reads, writes and membership tests require the same base and receiver and a key admitted by the carrier. Deletions require general access. | The writer handles native arrays and plain data properties. Accessor calls and reflective writes remain open. |
| [Array capacity](native.rs) | R2 | A request succeeds exactly when it fits a signed 32-bit offset after an 8-byte header and rounding to 1,024 bytes. Capacity covers the request and at least doubles when possible. | Slots occupy 8 or 16 bytes. The allocator supplies the memory. |
| [Dense arrays](../runtime/abi/src/layout/native.rs) | R2 | A known length or last index plus one qualifies exactly when 16-byte slots fit. Unknown extents fail. Overwrites keep the dense prefix, appends extend it by one, and gaps or `u32::MAX` require another path. | The frontend supplies bounds. The property store supplies the prefix and handles sparse writes. |
| [String length](native.rs) | R2 | `prefix + count × width` succeeds exactly through 1,073,741,823 bytes or 536,870,888 UTF-16 units. | Callers supply the spans, repetition count and unit. |
| [Variant selection](carrier.rs) | R2 | Selected cases must agree on the present type. The least carrier includes every required absence. Empty cases require `undefined`. | The caller supplies surviving tags, lawful equality and a finite iterator. |
| [Absent entries](absence.rs) | R2 | Absence growth joins marker sets. Fixed storage can share only compatible absences. A position beyond the source length admits undefined. | No graph producer supplies the storage category or length yet. |
| [Payload projection](carrier.rs) | R2 | Projection lists admitted tags in order and preserves whether each carries a payload. | The caller supplies the carrier and cases. |
| [Payload storage](carrier.rs) | R2 | A payload with a matching slot keeps its original case index, type and slot in declaration order. | Heap analysis supplies the slot map. Alias propagation and emitted dispatch have separate obligations. |
| [JSON field plans](record.rs) | R2 | Each source field in a successful plan maps to a target by name or tuple index. Every populated slot identifies its source and both types. | Target-only fields, conversions and recursive plans require separate checks. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | Schema admission requires every possible marker to have an allowed [serialized form](native.rs). Null survives. Undefined and omitted values yield omission in objects, null in arrays and no text at the root. | The caller supplies the position and marker sets. Codec execution and numeric conversion remain open. |
| [Numeric stores](native.rs) | R2 | A one-word numeric slot retains the supplied double bits or accepts exactly the whole numbers in its integer range. The integer reads back with its original value under the same signed interpretation used for WIT output. | Assumes the [numeric projections](../runtime/abi/src/number.rs), descriptor, memory access and [view dispatch](../runtime/std/src/json/view.rs). |
| [Marker decoding](native.rs) | R2 | Decoding recognizes a marker exactly when its tag or payload matches the representation’s encoding. | The encoding comes from `Absent::bits`. Memory access and generated tests remain outside the check. |
| [Specialized helpers](implementations.rs) | R2 | Calls to a helper and to its selected variant link one function, also across entries. A second variant for the same helper or a variant of a variant fails. | The linker collects the calls. Relocation and stack bounds apply the same selection outside the check. |

### Property observations

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Key overlap](property.rs) | R2 | Two keys overlap if they share a name or compatible array position. Distinct indices are disjoint. | Assumes interned spellings, number recognition and array-index parsing. |
| [Key projection](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | An unresolved argument projects to `Any`. Concrete names survive projection. | The transfer operation accepts descriptor keys. The HIR producer of such keys is missing. |
| [HIR references](reference.rs) | R3 | [Projection](projection.rs) derives operand requests and directed data effects from each recognized HIR reference. A membership test returns a boolean regardless of the stored value. Ordinary assignments yield the RHS. `Reflect.set` writes to the explicit receiver if present and yields a boolean. Updates require a read and a write. A hole or deletion publishes absence through both fixed and computed keys. Storing the value read from a missing property creates a present entry. | The [syntax mirror](hir.rs) lists the matched Perry variants. Ordinary `PutValueSet` repeats its target as receiver. Each operand is bound to the visitor result for its source expression. Recursive evaluation by the visitor and evaluation order remain open. Array index parsing, accessor dispatch and conversion side effects are outside this proof. |
| [Bound members](member.rs) | R3 | `Summary::instantiate` binds the base, receiver, key and port in one frame. Reads select the lookup base. Writes select the receiver. Every closed extension includes a possible miss for indexed array reads and the numeric built-in length of lists and strings. A presence test retains its key. A numeric index selects checked array access. Only the built-in size property of an array or string selects a length instruction. [Delivery](fact.rs) waits for both object and computed key in either arrival order. | Assumes a well-formed summary and declared identities. Accessors and implicit effects remain open. |
| [Access history](transfer.rs) | R3 | A matching write and read on one object derive a directed copy from the written register to the read result. Both insertion orders give the same answer. The same key on a different local object cannot witness the pair. | Assumes correct object identity. Exposed objects share a conservative identity. |
| [Typed operations](site.rs) | R3 | [Register and result plans](transfer.rs) select instructions preserving the post-state, identity, membership, values and type errors for plain fields, including deletion of configurable properties. A guarded path shares its operands. The result aliases the return slot. Each WIT result must validate the declared type. | Assumes evaluated operands, injective pointers and offsets, the active layout on a native hit, the reflective write permission and the validator predicate. Construction of pliron operations, accessors and runtime checks remain open. |
| [Runtime lookup](holder.rs) | R2 | A readable lookup selects the nearest own entry along the permitted chain. An inherited lookup that misses a numeric key on a typed array stops there and identifies that array. | [Heap reads](adapters.rs) supply ownership and a parent of strictly lower rank. Interpreting an explicit null prototype is part of the adapter. |

### Scheduling

One insertion log stores all facts. Register and member indexes hold offsets into it. A descriptor retains its original key and publishes a projection with the same part. Argument keys project to `Any`.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Subscriptions](packet.rs) | R3 | A query adds exactly its root slots, the objects it reaches and the field sources it reads. An indirect call also watches its target register. Empty rows remain observable. | Assumes the supplied call and its bound slots. |
| [Notifications](transfer.rs) | R3 | A new observation on a watched slot or object schedules its readers. Earlier subscriptions survive registration. | Each reader names a call or a module read. The kernel consumes pending readers before planning. |
| [Final decisions](kernel.rs) | R3 | [Admission](requests.rs) agrees with the required template and argument observations at every site. Adding supported requests that preserve existing requirements preserves these answers and acceptance. | Compares the required observations after propagation. It excludes generated identifiers and assumes successful interning. |
| [Reader queue](worklist.rs) | R2 | Taking the head removes exactly that reader from the pending set. A reader can be reactivated immediately. An empty queue has no pending reader. | Marks and queue agree at entry. The kernel checks each removed reader against its caller and site. |
| [WIT field names](names.rs) | R3 | `wit_field` interns the guest spelling of each wire key. [Argument expansion](arguments.rs) writes each field on its own object at that key. The SDK and ABI use the same case conversion. | The interner preserves UTF-8 bytes. The WIT visitor supplies the declared names and types. |
| [Argument admission](arguments.rs) | R3 | Every parameter enters one ordered call with its wire type or, for a raw export, the type requested by its formal. An open formal admits dynamic values. Every union arm flows into its parent. Each list, tuple and record has a fresh identity and receives its own children. [WIT options](unions.rs) include null. [Omitted arguments](agenda.rs) receive undefined. | Starts with a well-formed summary, normalized parameter types and an empty adapter. The type table supplies complete fields in declaration order. |
| [Batch closure](transfer.rs) | R3 | `Transfer::finish` computes the unique least fixed point of the [interaction rules](fact.rs). Extending a closed answer gives the same answer as starting with both batches. More inputs cannot remove facts. A region with no seeds or first incoming derivation stays unchanged. | Every set of identities containing the inputs contains the result. Requires a closed graph and stable interning. The driver must provide all input facts. |
| [Transitive exclusions](dependencies.rs) | R3 | The remaining choices form the greatest subset of the initial permissions closed under all requirements. Each rejection has a [finite path](law.rs) to an allocation or an incompatible write. A cycle with no such path survives. | Each client must supply all edges and initial exclusions. |
| [Relative objects](packet.rs) | R3 | Every reference in a lookup key has a finite path from an actual argument. A request preserves alias equality and reports register and field observations with their subscriptions. Delivery restores the supplied identity at each relative position, including writes through an argument. | Assumes valid input positions and an ordered table of names. An explicit argument can alias module state. |
| [Live arguments](kernel.rs) | R3 | Applying a summary retains the actual object names for that site and preserves other sites. At handoff each reused application with object inputs receives one complete binding from a reachable caller. The formal ranges are disjoint. | Selects a witness for storage. The separate placement obligation determines which layouts can share a body. |
| [Returned aliases](kernel.rs) | R3 | Different reply positions and sites own distinct fresh names. Replay links each to its current producer. [Resolution](packet.rs) reaches the same fixed point through any forwarding link. [Receiver lookup](issue.rs) uses it to select the producer’s body. | Concerns names in the supplied answer. Fresh names are abstract. Heap allocation remains a MIR operation. |
| [Closure environments](issue.rs) | R3 | For a matching closure allocation the opener gets its producer’s instructions independently of emission order. Forwarded fields retain the declaring frame, register, storage and initialization policy. | Assumes a unique receiver, enclosing templates numbered before children and the supplied capture list. The pliron writer interns the corresponding record types. |
| [Module bindings](kernel.rs) | R3 | Each module read outside the initializer enters the queue independently. Its request starts at the declaration slot. An import or reply reaching its allocating group restores the allocation’s own name. Other groups reuse a name per imported object. A reply restores the caller’s name or the original object at the root and directs rebindings to the caller’s module namespace. | The input layer assigns declaration IDs. The initializer occupies frame zero. Covers abstract identities and effects. The writer must still preserve aliases across physical layouts. |
| [Call placement](contexts.rs) | R3 | Every live application reaches an emitted body. Each placement preserves its template and call targets. For a synchronous call with a unique record or list on both sides, the chosen result and receiving register have equal storage handles. Nested references follow the reply’s field bindings. | [Planning](transfer.rs) starts from closed facts. The first request for a layout supplies the field bindings. Equal handles alone do not prove that different bindings have identical future effects. |
| [Body sharing](instances.rs) | R3 | Two placements share a representative exactly when all finite call paths have equal layout observations. | Labels observe templates, call count and ordered handles for parameters, bindings, results and receiving registers. The interner supplies the handles. |
| [Context quotients](quotient.rs) | R3 | Renaming commutes with closure exactly when the image is closed. Each original slot keeps its publications if incoming producers match or the missing copies already deliver their observations there. | Renaming fixes heap identities. Exact reuse across recursive activations is conditional on this criterion. |
| [Scalar results](agenda.rs) | R3 | For every bound expression, the closed set contains the result domain for each combination of operand observations. Local and member updates share one numeric conversion. The old and new registers share its domain. Only the new value flows to the write. | Starts at the projected expression. This covers the types of successful results. Primitive conversion effects, exceptions and operation construction remain open. |
| [Call bindings](agenda.rs) | R3 | One invocation binds fixed, omitted, spread and rest positions together with normal, exceptional and escaping results. Promise calls expose the handle and route eventual outcomes separately. [Composition](relations.rs) preserves the direction of each mapped effect. | Assumes well-formed summaries and initial export arguments. |
| [Program closure](kernel.rs) | R3 | Each new member installs its effects and schedules its sites. Recursive edges deliver every argument and exit. Other calls enter by a normalized request and apply the observed reply to the corresponding caller. A changed target must be reconsidered before sealing. | Assumes the supplied component map. A non-unique target prevents specialization. Cross-activation precision and complete HIR coverage remain open. |
| [Reachable writes](index.rs) | R3 | A fixed or composite layout requires a consistent set of permissions containing the slot. The set includes every referenced object and every value written into it, transitively. The greatest such set retains unrelated objects and consistent cycles. | Assumes all writes appear in the closed graph. A general or unknown layout adds no fixed field requirements of its own. |
| [Nested storage](records.rs) | R3 | A field or list column retains a child exactly when at least one write contributes and all writers agree on one allocation and type. Each projected root sent to the builder supplies the closed [table of child layouts](index.rs). Each constructor uses the projected child, its forward handle or general storage for a back edge to an active list. A parent can finish only when all its dependencies are available. No unfinished record survives successful construction. | Named types must be acyclic. The interner must reserve and fill a unique record handle. |
| [MIR constructors](construction.rs) | R3 | Each selected carrier determines its constructor and operands. Declared and merged fields preserve their UTF-8 keys, order, child requests and optionality. Tuples, variants and mixed values preserve all operands. An outer absence applies to the whole result. List elements and optional values widen signed i32 to f64 so an absence marker cannot alias an integer. | Assumes pliron implements each raw constructor. The handle interpretation must respect closed child decisions, forward references and recursive list widening. |
| [Fresh storage](index.rs) | R3 | When one local allocation supplies the present value and its data writes are complete, eligible registers and results use the exact union per initialized key. Null and undefined affect presence without competing for the allocation. Every alias passes through selection with its own permission, absence and access policy. Field lookup can reuse the declared directory when the projected keys agree. A list uses one element union for present positions. Array holes use the presence map. Record deletion, unknown keys and pending writers rule out this projection. | The HIR visitor supplies the initial key set. Multiple identities can still need general storage. |
| [Mutable storage](index.rs) | R3 | For each fixed array, tuple or record candidate, every write on every possible receiver must target an admitted key and store only values covered by that position. Aliases reuse a verdict only for the same object and layout within one closed graph. A conflict forces general storage, guards a requested guest use and rules out direct WIT return. | The candidate supplies the direct positions. Allocation types supply nested positions. Runtime storage transitions remain open. |
| [Guest copies](movement.rs) | R3 | Each [issued copy](issue.rs) uses its propagation edge. Delivery preserves the local, return or throw destination. Throws always have a packing accepted by the exception channel. Every admitted packing returns the original scalar or allocation identity on readback. A case keeps its tag and payload type. The [optional branch sequence](../crates/perry-mir/src/movement.rs) translates omitted, undefined and null separately. Only the present arm converts the payload. | Requires an inhabited source and normalized handles. Pliron supplies compatible views, case lookup and raw constructors. The proof assumes individual casts, boxing, sentinel tests, branches and block arguments implement their specified operations. It excludes raw raise and rethrow instructions, machine encoding and register assignment. |
| [WIT dispatch](root.rs) | R3 | The declared port and actual handle determine the conversion. A missing port or mismatched operand fails. [Dispatch](movement.rs) proves the packing precondition for direct moves and requires checked projection on uncertain results. A writable import requests a snapshot. | Assumes the source value inhabits the selected carrier. Snapshot execution, raw case labels and canonical ABI writes remain outside the proof. |
| [Root decisions](transfer.rs) | R3 | Each register has its own access policy. A placed heap result uses the receiving handle. Other results use the locally selected carrier. A parameter or local annotation requests an access without adding a value. Each [WIT instruction](root.rs) names the original operand and contract. Inputs go from the declared handle to guest storage and results go in reverse. Both request validation even on equal handles. Internal uses preserve their individual access policy. A list skips adaptation only if its one returned object retains the required layout and has a single matching element observation. | The raw interner supplies handles. Capture flags follow template order. [Transfers](movement.rs) cover both ports. An open input requests writable storage and an incompatible result requests a check against the wire type. The original world binding, nested path construction, pliron operations and runtime checks remain outside this proof. |
| [Named fields](context.rs) | R3 | Both contextual arms and alias writes require a matching declaration. The index contains exactly the positions of that name, each once. | One shape per lookup batch. The visitor supplies known literals. |
| [Literal context](context.rs) | R2 | For a union, only one compatible record can supply field requests. An extra field or contradictory literal excludes an arm. Unknown discriminants leave every otherwise compatible arm eligible. | The HIR visitor supplies field names and known literals. Only closed records participate. |
| [Descriptor closure](fact.rs) | R3 | Each declaration publishes its projected key. Consumers copy projections in both arrival orders, including cycles. | HIR coverage of descriptor producers is open. |
| [Number products](precision.rs) | R3 | For every pair in the supplied intervals, an ordinary product selected for integer arithmetic fits the consecutive binary64 integers. An observed product also fits the selected register and cannot be negative zero. A truncating addition or subtraction retains its candidate width. | [Issue](issue.rs) preserves the operator and its inputs. Ordinary multiplication starts in Number. `Math.imul` starts in an explicit wrapping register. The MIR analysis supplies operand intervals, demand and declared types. Pliron construction, downstream rewriting and IEEE rounding are outside the proof. |
| [Return demand](requirements.rs) | R3 | A declared integer width keeps the demand and queue unchanged. Otherwise a request takes the least join. Only strict growth adds a result job, and an existing job stays in place. | MIR supplies the signature and current demand. Delivery to return sites lies beyond the queue. |
| [Dependency routing](requirements.rs) | R3 | [Value state](../crates/perry-mir/src/facts/state.rs) determines the visible changes for each port. A change to range, presence, promise outcome or regex facts schedules the input argument. Demand can mask a carrier change. An operand observes widening while a parameter ignores it. | MIR supplies the states, dependency, specialization flag and cursor. The model compares regex shapes by identity. Propagation to the next value remains open. |

## Time complexity

Let B count initial queue entries, including duplicates. Let P sum the product of exports and consumers at each register. Let D count distinct original descriptors and M count opposite-port pairs on one object with compatible index buckets. Δ measures growth across one batch.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Body count](requests.rs) | R3 | For any nonnegative source cost per template, the [issued plans](transfer.rs) cost at most the sum of template costs multiplied by their respective numbers of admitted layouts. | Bounds emitted copies. Distinct analysis requests, partition lookup work and final encoded bytes require separate bounds. |
| [Member matching](index.rs) | R3 | New accesses read exactly ΔM entries in insertion order. A duplicate reads none. Each fresh access adds two postings and looks up at most two lists. | Text, symbol, index and capture lists are disjoint. Canonical decimal text shares the matching index. Unresolved keys can visit the whole opposite list. The descriptor part can still rule out a flow. |
| [Batch work](transfer.rs) | R3 | Each queue removal probes the insertion log once. Candidate reads total Δ(P + M). Probes total B + ΔD plus one per productive pair, at most B + Δ(P + D + M). The last arrival owns each pair, including two new facts. | The [log adapter](adapters.rs) counts insertions and indexed reads. This excludes internal hashing, allocations, notification scans and reader execution. |
| [Fact delivery](transfer.rs) | R3 | Extending the closure spends no additional log reads on layout invalidation. Each of the two escape queries traverses the final log once. | The permission graph has at most one edge per input fact. Planning and allocation have separate costs. |
| [List result](index.rs) | R3 | The WIT element witness reads one log entry for a singleton row and zero for any other length. | The posting list is already indexed. Runtime validation is separate. |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. MIR determines how often it presents that dependency. |

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Fact storage](index.rs) | R3 | The log stores each distinct fact once. A register publication has one offset. A member access has two, one for its direction and one for its key class. | The count covers log entries. Allocated capacity and peak scratch space remain open. |
| [Subscriptions](transfer.rs) | R3 | Each row retains at most one entry per reader. | The initial reader lists are unique. |
| [Pending work](worklist.rs) | R2 | The queue contains no duplicate reader. | A reader can run again after removal. This bounds queue occupancy, leaving service cost open. |
| [MIR queue](requirements.rs) | R2 | Each pending job and each waiting call occurs once. A pop removes the first job and releases its membership. Calls that wait for an argument come after every pending job, and the queue runs dry only when none is left. | Both queues use the same FIFO and the pliron set contract. The caller constructs the context for a waiting call. |
| [Weak tables](ephemeron.rs) | R2 | A full table gets room for twice its live entries, in at most eight buckets or four per live entry. | The collector clears the keys of dead entries. A table without insertions keeps its buckets. |

## Mutations

These are checks on the named operations. The last column names the contract expected to fail. They do not measure compiler coverage. *Work only* and *space only* defects verify under `--cfg ignore_work` and `--cfg ignore_space`.

| Owner | Defect | Must fail |
| --- | --- | --- |
| `FramePlan::transmit`, `Crossing::send` | Change the port, ignore the source handle, skip a move, alias a snapshot or bypass validation | WIT dispatch |
| `Packing::write`, `Payload::present`, `Payload::emit_optional` | Drop boxing or promotion, inject the wrong tag, lose an omitted argument, exchange markers, use the source sentinel or trap on a present payload | Guest copies |
| `wide::lower` | Lose a sign or high limb, exchange signed bounds, skip a range check or accept a foreign reference | 64-bit WIT output |
| `Crossing::project` | Decode an export with JSON omission rules or the source descriptor | Wire conversion |
| `Node::checked`, `convert` | Change a payload, drop a child, accept an unknown case, invert a status, wrap a nested value as success, read a different field or store into the wrong position | Wire conversion |
| `Applied::receive`, `Applied::reply` | Drop a rejecting promise, invent a normal return, read a promise as a record, await an ordinary call or use the caller as the target | Call outcomes |
| `AbsenceStorage::after` | Keep the absences of growing storage | Absent entries |
| `AbsenceStorage::shares` | Share fixed storage that admits different absences | Absent entries |
| `AbsenceStorage::shares` | Keep iterators apart whose collections admit different absences | Absent entries |
| `Absence::beyond` | Admit `undefined` for every element of a tuple | Absent entries |
| `Absence::beyond` | Admit no absence for a source without a fixed length | Absent entries |
| `Property::unresolved` | Return argument keys unchanged | Key projection |
| `Property::unresolved` | Map argument keys to the first index | Key projection |
| `lookup_holder` | Skip a typed array that claims the key or report the receiver in its place | Runtime lookup |
| `Reference::bind` | Exchange the target and value of an assignment | HIR references |
| `Summary::construct`, `Addressing::declared`, `receive`, `Index::select`, `FramePlan::member` | Repeat the first initializer, require an optional field, suppress an initial miss, or bypass a receiver check | Record construction and member addressing |
| `Summary::iterate`, `Summary::element`, `Member::bind`, `FramePlan::member` | Read another collection, collapse a range to one value, fill a hole, change the destination or omit the iteration register | Array construction |
| `Summary::element`, `Summary::project`, `Log::gather` | Omit a hole, erase a spread value, store through a deletion or propagate absence to the destination of a copy | HIR references and fresh storage |
| `Summary::argument`, `Dispatch::invoke`, `Invocation::argument`, `Applied::reply` | Lose the first spread, switch caller, use another argument position or return into the wrong frame | Call bindings and guest copies |
| `Instructions::new`, `Instructions::next`, `Branch::carry` | Use another frame’s targets, drop a member access, repeat an instruction or skip the first iteration | Instruction order |
| `FramePlan::member`, `Decision::command` | Replace membership by a load, conflate assignment and reflective writes or swap the target and receiver | Typed operations |
| `Summary::project` | Ignore the explicit receiver, lose the computed key or supply the status independently of the edit | HIR references |
| `Reference::bind` | Visit the wrong expression as the assigned value or omit a receiver | HIR references |
| `Member::bind` | Use the base register as the computed key | Bound members |
| `Reference::storage` | Write on the lookup base instead of the receiver | Bound members |
| `Effect::instantiate` | Skip a member instruction | Bound members |
| `fact::receive` | Replace a known key with a wildcard | Bound members |
| `Index::partners` | Match a different receiver or read the same port on both sides | Member matching |
| `Access::connect` | Connect distinct objects or skip a reader that arrives last | Access history |
| `TypeTable::wit_field` | Intern a hyphenated wire spelling unchanged | WIT field names |
| `Summary::adapt` | Replace source types with dynamic, read the first formal for every position, cross arguments, reverse a union copy, omit an arm or write on the child | Argument admission |
| `TypeTable::wit_option`, `Invocation::bind` | Exchange null and undefined | Argument admission |
| `Frames::refine`, `Frames::partition` | Ignore a port or successor, split equal layouts or stop before convergence | Body sharing |
| `Dispatch::pack`, `Transfer::plan` | Issue every application, redirect a call or omit a layout | Body count and body sharing |
| `Interface::send`, `Transfer::shape`, `Transfer::frame`, `Contexts::connect` | Omit a nested field, substitute the receiver, ignore a caller’s result layout or redirect a call | Call placement |
| `Dependencies::greatest` | Skip a parent, requeue a child or rule out an entire cycle without a conflict | Transitive exclusions |
| `Effect::growth`, `receive`, `Log::project` | Attach a gap to another receiver, exclude index one, drop gap propagation or reject native hole storage | Array construction |
| `Summary::instantiate` | Route an output to its source, skip an effect or omit a built-in length or possible array miss | Call bindings |
| `Decision::command` | Read instead of checking presence, exchange receiver and value or bypass a guard | Typed operations |
| `Local::finish`, `project_local`, `enclose`, `Link::bind` | Merge module identities, reverse a write, omit an initializer, reuse a module value after a call, exchange capture registers or drop a read | Lexical projection |
| `Binding::record` | Ignore a later initializer, lose a forwarded write, reorder observers or turn a read into an assignment | Binding histories |
| `Binding::select`, `Transfer::plan` | Ignore a sibling, use another receiver, wait for a late declaration, copy before initialization, drop a capture or defer past an earlier retaining write | Capture lifetimes |
| `Capture::command` | Read a different slot, rotate the wrong loop, carry on exit, replace a write by initialization or keep using the old frame after promotion | Binding operations |
| `FramePlan::member`, `Addressing::for_storage`, `Addressing::accepts` | Swap base and receiver, ignore a missing field, skip a projected name, admit the first index past a tuple, ignore absence or address tagged data directly | Member instructions and addressing |
| `Index::elements` | Read a different slot, confuse an empty row with a mixed one or accept a repeated element | List result |
| `Transfer::plan` | Substitute the list element slot for the result or omit WIT validation | Typed operations |
| `Fact::calculate`, `fact::receive`, `Summary::update` | Read the wrong operand, lose string concatenation, truncate a product, force a numeric update to `number`, swap prefix and postfix or skip the writeback | Scalar results |
| `Invocation::bind`, `Invocation::returns_promise` | Expose a pending payload or rejection synchronously or skip an argument | Call bindings |
| `request`, `Interface::observe` | Add an unconnected object to the key or subscribe to an unrelated slot | Relative objects and subscriptions |
| `Link::bind`, `Kernel::start`, `Kernel::load`, `Module::resolve`, `Tables::restore` | Redirect a module read, skip a subscription or its values, conflate two objects, lose the original identity at reentry, check only the group leader or send a write to the wrong group | Module bindings |
| `Interface::observe`, `Names::bind`, `Interface::send` | Drop a property or subscription, lose an alias, send a write to another object or exchange exits | Relative objects |
| `Effect::instantiate` | Merge allocations across frames or drop a member | Program closure |
| `Kernel::enter`, `Kernel::apply`, `Tables::restore`, `feedback` | Ignore a request, omit the input or reply, cross fresh names between calls, drop a recursive argument or exchange exits | Program closure |
| `Kernel::close` | Accept an incomplete target table or reject a supported extension | Final decisions |
| `Instructions::next`, `ValueClass::from_tag` | Lose a function or array, replace a record with an array, change the destination, function identity or runtime function tag | Allocation readback |
| `Instructions::next` | Use another caller’s callback target | Instruction order |
| `Kernel::close`, `Tables::activate` | Bypass selection, retain an inactive call or drop an input range | Live arguments |
| `Store::fresh`, `Store::rebind`, `OriginId::original` | Freeze a link, create a self-loop or follow only one step | Returned aliases |
| `Instructions::environment`, `Instructions::captured` | Skip a factory, substitute the reader, switch slots or snapshot a shared binding | Closure environments |
| `Transfer::finish` | Bypass propagation | Batch closure |
| `Index::partners` | Mix unrelated capture keys, skip the later write, forget a wildcard or drop a consumer | Batch closure |
| `Fact::interact` | Reverse a directed copy or publish an unprojected key | Descriptor closure |
| `Index::record` | Probe a duplicate twice | Batch work |
| `Offsets::push` | Reverse the first two positions or drop one when the list grows | Batch work |
| `Index::record` | Queue each delivery twice | Batch work |
| `notify` | Skip a waiting reader | Notifications |
| `Transfer::subscribe` | Drop an empty slot or an earlier listener | Subscriptions |
| `Kernel::start` | Watch the wrong return row or omit its element read | Root decisions |
| `Log::gather` | Retain alternatives from the previous result or collapse two identities into one | Root decisions |
| `Index::check` | Reverse an edge, skip a child or rule out an unrelated alias | Reachable writes |
| `Log::project`, `Index::supports` | Skip a conflicting write, reject every fixed layout or reuse a verdict for another object or layout | Mutable storage |
| `kernel::seal` | Discard a completed specialization | Final decisions |
| `Cell::include` | Keep the first or last disagreement, or drop a repeated alias | Nested storage |
| `Index::check`, `Index::select`, `Edge::of` | Omit a child, detach the table or use the parent identity | Nested storage |
| `Log::project` | Read another object’s writers, skip a write or treat deletion as a value | Fresh storage |
| `Index::select` | Use the wrong allocation or type, skip the receiving guard or discard a fresh projection | Fresh storage |
| `Index::select` | Keep a conflicting layout or box a compatible one | Mutable storage |
| `Pool::project`, `enqueue`, `Pool::resolve` | Skip a child, change its identity, finish out of order, bypass a reservation or reuse a tuple as a record | Nested storage |
| `Shape::build`, `Product::build`, `Pool::intern` | Rename a field, erase optionality, replace a list with a promise, drop a case payload or erase a closure environment | MIR constructors |
| `Pool::signature`, `FramePlan::crossing`, `Instruction::cross` | Substitute a result or operand, skip a result, reverse the handles or change the WIT port | Root decisions |
| `Crossing::transport` | Keep a fixed view of a writable input, skip an optional child, swap ports, pass an unchecked result or force every result through a decoder | Root decisions |
| `Instructions::next`, `Assignment::deliver`, `Movement::packing` | Drop a throw, redirect a return, overwrite a different local, force an exception handle, skip a conversion, reverse presence inclusion, change either endpoint, pick case zero or forge a compatible view | Guest copies |
| `Transfer::plan` | Skip input validation, use the result type on a parameter, validate a guest annotation, bypass the layout builder, lose absence or validation, substitute the first register or accept a different element type | Root decisions |
| `TypeTable::find_field` | Index a different name, repeat an offset or skip the write filter | Named fields |
| `TypeTable::literal_context` | Discard the unique match in a union | Literal context |
| `Worklist::take` | Leave the head marked after removing it | Reader queue |
| `Queue::request` | Raise the demand without queuing its job | Return demand |
| `Queue::revisit` | Queue the operation at the first-pass cursor | Operation revisits, work only |
| `ValueState::facts` | Expose a refined domain under original demand | Dependency routing |
| `ValueFacts::parameter` | Propagate the widening flag | Dependency routing |
| `Queue::revisit` | Ignore a changed demand on a joined promise | Dependency routing |
| `Queue::pop` | Serve a waiting call before a pending job | MIR queue |
| `Queue::pop` | Run dry while calls wait | MIR queue |
| `Implementations::visit` | Link the function that the call names instead of the selected one | Specialized helpers |
| `Implementations::visit` | Ignore the functions of earlier entries | Specialized helpers |
| `Implementations::select` | Record the generic helper only | Specialized helpers |
| `Implementations::select` | Redirect the variant to the generic helper | Specialized helpers |
| `Implementations::assign` | Accept a second variant | Specialized helpers |
| `Queue::wait` | Lose a waiting call | MIR queue |
| `ephemeron::buckets` | Leave no room beyond the live entries | Weak tables |
| `Width::join` | Keep the left width when no integer holds both | Monotone updates |
| `FramePlan::calculation`, `precision::decide`, `product` | Wrap every multiplication, use floating point for `Math.imul`, lose a mixed corner, ignore negative zero or truncate before rounding | Number products |
| `Interval::coverage` | Prefer signed integers | Integer coverage |
| `Interval::coverage` | Return the input as its envelope | Integer coverage |
| `Interval::coverage` | Use the unsigned range as the envelope where a signed integer also fits | Integer coverage |
| `Integer::exact_common` | Ignore the left operand’s range | Integer joins |
| `Absence::refine` | Keep all states after a false loose test | Absence tests |
| `TypeTable::merge_records` | Ignore a read-only field, skip a required row or advance the count on an optional field | Record fields |
| `Record::optional` | Require an omitted field or mark every field optional | Record fields |
| `TypeTable::union` | Keep only the first input | Alternatives |
| `Bound::join` | Retain disagreeing refinements | Value order |
| `Values::read` | Drop undefined when reading a missing key | Value order |
| `fits_i32` | Accept the next larger exponent | Common bound |
| `TypeTable::case` | Exchange success and failure, make an optional payload mandatory or accept a broad boolean | Closed cases |
| `TypeTable::combined` | Keep only the first mixed record or drop a scalar tag | Union representation |
| `TypeTable::decide` | Change an array element or promise reason, lose absence or assign a scalar to an open value | Union representation |
| `TypeTable::decide` | Compare only the common bounds, bypass validation or validate the wrong type | Boundary policy |
| `Elements::capacity` | Omit the header from the limit | Array capacity |
| `ArrayExtent::dense` | Accept an unknown extent | Dense arrays |
| `StringUnit::extend` | Truncate the total to 32 bits before comparing it | String length |
| `Carrier::select` | Skip cases without a payload | Variant selection |
| `Carrier::project` | Mark every tag as carrying a payload | Payload projection |
| `payload_layouts` | Give every payload the first case index | Payload storage |
| `json_copy::record::project` | Match record fields by position | JSON field plans |
| `Absent::serialized` | Write an undefined field as null | JSON absence |
| `Repr::number_word` | Drop an integer write, truncate overflow, reject an endpoint or lose the low bit of a negative value | Numeric stores |
| `Absent::decode` | Read a numeric marker from the payload | Marker decoding |

## Verification

Run the [Verus crate](verify.rs) from the repository root. It includes production Rust under `cfg(verus_keep_ghost)`. Cargo builds those operations without the annotations. [Trusted adapters](adapters.rs) model collections, binary search, compiler tables, calls and heap reads on a 64-bit host. [CI](../.github/workflows/ci.yml) supplies the [pinned verifier](verus.nix) through `nix shell .#verus -c`.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
