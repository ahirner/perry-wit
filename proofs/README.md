# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests, mutations and measurements provide separate evidence.

## Open connections

Direct calls and ordinary member effects run to closure for a subset of HIR. Export selection and emission still stop compilation.

| Path | Open work |
| --- | --- |
| `Program::seed` | Complete WIT projections and resource bindings. Field registration covers a supplied record field. Traversal must still supply all fields and each owning object. |
| `Program::evaluate` | Cover indirect calls, captures, descriptors, arithmetic, remaining control flow and implicit effects. Prove the recursion strategy and the driver reach closure. |
| Dynamic inputs | Supply explicit conservative observations when the HIR leaves an operand open. A missing register is an internal error. |
| Layout selection | Prove alias expansion, record grouping and class layout. Connect storage and coercion to MIR construction and guards. |
| `Program::export` | Supply the returned identity, evidence row and required layout for each WIT declaration. |
| `Program::emit` | Supply result and local storage to MIR from closed facts. An unresolved binding cannot use a declaration as evidence. |

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Stored projections](law.rs) | R1 | Two members of sets that contain only projected values are equal when their projections agree. | Each domain supplies its projection. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, delivery phases, widths, demand and their optional forms. |
| [Integer coverage](numeric.rs) | R2 | Coverage selects the narrowest fitting 8, 16, 32 or 64-bit integer, preferring unsigned for nonnegative intervals. It returns `None` exactly when none fits. The envelope is the largest interval that stays inside every integer range containing the input. | The use of the envelope by MIR widening remains open. |
| [Integer joins](numeric.rs) | R2 | `exact_common` returns the least integer range containing both domains when one exists. The wrapping order places `U64` above every integer. | The caller chooses between value preservation and wrapping. |
| [Value order](domain.rs) | R2 | A bound orders the value class and an optional literal or layout refinement. The least join keeps precisely the shared refinements. A property read preserves null and converts missing to undefined. Explicit widening covers all previous values. | The caller supplies the growth signal and the input bounds. |
| [Alternatives](unions.rs) | R3 | `TypeTable::join` produces exactly the union of the two input sets. Empty rows contribute no alternatives. Inclusion checks every source alternative against a covering destination. | Raw type and list interning, ordering in binary search and single-element slices use [storage contracts](adapters.rs). Structural subtyping of distinct record identities is outside this check. |
| [Common bound](values.rs) | R3 | [Observation](kind.rs) classifies each stored type, retaining the literal or layout ID. Folding the alternatives yields the least common bound. An integer double must fit i32 and preserve the sign of zero. | The classifier takes the stored kind and its ID. It does not resolve source names or authorize arithmetic rewrites. |
| [Record fields](records.rs) | R3 | For supplied closed shapes, `merge_records` includes every key once. Each key retains its possible values, omissions and read-only constraints. Following a finite path through its alternatives reaches exactly the leaves reachable from the original rows, even on a cyclic graph. | Field and type IDs must refer to existing entries. The interner appends immutable rows. Selection of the input shapes and generation of field loads remain open. |
| [Variant arms](representation.rs) | R3 | A closed case has a literal tag. Every runtime field is required and each selected payload comes from a `val` field. A result layout requires a present boolean `ok` in every input arm. | Given the interned shape and the capture-free bitmap. Constructing the value and checking the payloads of a result remain open. |
| [Union representation](choice.rs) | R3 | `TypeTable::plan` takes the least bound of normalized arms. Each present scalar has its carrier. Each missing state survives. Mixed values with distinct tags, known functions and closed variants with distinct labels retain their alternatives. Widening to unknown selects general storage. | The caller supplies normalized alternatives and capture evidence. The graph and MIR consumer remain unconnected. |
| [Boundary policy](domain.rs) | R2 | Empty observations stay pending. Direct guest access requires inclusion. WIT access requires validation. | Selection of the requested view, guard execution and boundary validation remain open. |
| [Absence tests](absence.rs) | R2 | A branch retains exactly the admitted states consistent with its test. Strict tests group omitted values with `undefined`. Loose tests also include `null`. | MIR supplies the input states and the branch outcome. |

### Representation

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Array capacity](native.rs) | R2 | A request succeeds exactly when it fits a signed 32-bit offset after an 8-byte header and rounding to 1,024 bytes. Capacity covers the request and at least doubles when possible. | Slots occupy 8 or 16 bytes. The allocator supplies the memory. |
| [Dense arrays](../runtime/abi/src/layout/native.rs) | R2 | A known length or last index plus one qualifies exactly when 16-byte slots fit. Unknown extents fail. Overwrites keep the dense prefix, appends extend it by one, and gaps or `u32::MAX` require another path. | The frontend supplies bounds. The property store supplies the prefix and handles sparse writes. |
| [String length](native.rs) | R2 | `prefix + count × width` succeeds exactly through 1,073,741,823 bytes or 536,870,888 UTF-16 units. | Callers supply the spans, repetition count and unit. |
| [Variant selection](carrier.rs) | R2 | Selected cases must agree on the present type. The least carrier includes every required absence. Empty cases require `undefined`. | The caller supplies surviving tags, lawful equality and a finite iterator. |
| [Absent entries](absence.rs) | R2 | Absence growth joins marker sets. Fixed storage can share only compatible absences. A position beyond the source length admits undefined. | No graph producer supplies the storage category or length yet. |
| [Payload projection](carrier.rs) | R2 | Projection lists admitted tags in order and preserves whether each carries a payload. | The caller supplies the carrier and cases. |
| [Payload storage](carrier.rs) | R2 | A payload with a matching slot keeps its original case index, type and slot in declaration order. | Heap analysis supplies the slot map. Alias propagation and emitted dispatch have separate obligations. |
| [JSON field plans](record.rs) | R2 | Each source field in a successful plan maps to a target by name or tuple index. Every populated slot identifies its source and both types. | Target-only fields, conversions and recursive plans require separate checks. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | Schema admission requires every possible marker to have an allowed [serialized form](native.rs). Null survives. Undefined and omitted values yield omission in objects, null in arrays and no text at the root. | The caller supplies the position and marker sets. Codec execution and numeric conversion remain open. |
| [Marker decoding](native.rs) | R2 | Decoding recognizes a marker exactly when its tag or payload matches the representation’s encoding. | The encoding comes from `Absent::bits`. Memory access and generated tests remain outside the check. |
| [Specialized helpers](implementations.rs) | R2 | Calls to a helper and to its selected variant link one function, also across entries. A second variant for the same helper or a variant of a variant fails. | The linker collects the calls. Relocation and stack bounds apply the same selection outside the check. |

### Property observations

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Key overlap](property.rs) | R2 | Overlap accounts for shared text or symbol names and compatible index positions. Distinct concrete indices stay disjoint. Selector matching respects descriptor parts. A stored selector that can match a different key is reported as such. | The [name adapter](adapters.rs) supplies interned spellings, decimal indices and numeric names. |
| [Key projection](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | An unresolved argument projects to `Any`. Concrete names survive projection. | The transfer operation accepts descriptor keys. The HIR producer of such keys is missing. |
| [HIR references](reference.rs) | R3 | `Reference::of` preserves the receiver of an ordinary assignment, its right-hand side and its fixed or computed key. Reads, updates and deletes keep their distinct operations. | The [syntax mirror](hir.rs) lists the matched Perry variants. Ordinary `PutValueSet` repeats its target as receiver. An explicit `Reflect.set` receiver is outside this projection. Numeric key parsing uses the array index adapter. |
| [Bound members](member.rs) | R3 | `Transfer::resolve` binds a member in one frame, observes its owner and computed key, and expands every identified object against every observed key. Both reads subscribe even on empty rows. | The HIR visitor builds the registers. Their correspondence to the reference operands remains open. A local object has one identity per observation. An open reference uses a shared exposed object. Exposure analysis remains open. |
| [Access history](transfer.rs) | R3 | For any history, a fresh read connects to every matching prior write on its object. A fresh write reaches every matching prior read. Other objects keep their histories. Duplicate registrations leave the graph unchanged. | The interner identifies equal names. The driver supplies every HIR access. |
| [Runtime lookup](holder.rs) | R2 | A readable lookup selects the nearest own entry along the permitted chain. An inherited lookup that misses a numeric key on a typed array stops there and identifies that array. | [Heap reads](adapters.rs) supply ownership and a parent of strictly lower rank. Interpreting an explicit null prototype is part of the adapter. |

### Scheduling

A transfer row stores each observation in its export log. Descriptors keep their original keys separately. Exporting a descriptor preserves its part and maps argument properties to `Any`.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Subscriptions](transfer.rs) | R3 | Both collection and singleton observation register the reader on the observed row, including empty rows. Subsequent propagation preserves every registration. | A registration lasts for the lifetime of the graph. Callback scheduling still needs a producer. |
| [Notifications](transfer.rs) | R3 | Publishing an observation or attaching a new edge leaves every affected reader pending. A new original descriptor also wakes readers when its projection already exists. | The worklist starts coherent. Servicing pending readers remains a driver obligation. |
| [Reader queue](scheduling.rs) | R2 | Taking the head removes exactly that reader from the pending set. A reader can be reactivated immediately. An empty queue has no pending reader. | Marks and queue agree at entry. The driver still has to service each removed reader. |
| [WIT field names](names.rs) | R3 | For each supplied record field, the graph registers a write from the input slot on the supplied object at the guest's camel-case key. The same conversion generates the SDK name. | The interner preserves the supplied UTF-8 bytes. WIT traversal and object allocation remain outside the proof. |
| [Argument admission](transfer.rs) | R3 | An absent WIT option adds null to the least closure. An omitted JavaScript argument adds undefined. Existing readers of the parameter see that distinction. | The entry visitor classifies the input and supplies its row. Runtime lifting and validation remain open. |
| [Batch closure](transfer.rs) | R3 | For every complete batch, `Transfer::apply` adds exactly its bound edges and reaches the unique least fixed point of [direct propagation](relations.rs). Extending the seeds or edges can only add observations. A region with closed inputs stays unchanged if it gains only identity edges and no seeds. | Requires a closed graph and allocated registers. The driver must supply all HIR effects and service pending readers. |
| [Call bindings](relations.rs) | R3 | Applying a direct call connects actuals and the receiver to the formals, including omitted arguments, and routes the result, exception and escape channels back to that caller. Composition of symbolic actions preserves both endpoints. | The driver supplies the target, register map and omitted-argument slot. Allocation, capture and recursive frame reuse remain open. |
| [Argument prefixes](binding.rs) | R2 | A spread preserves all earlier fixed positions. | No active producer installs a spread call yet. |
| [Element copies](transfer.rs) | R2 | Given a resolved pair and distinct rows for distinct identities, `element_type` installs the directed edge and observes the source. `list_root` selects a direct export only on matching identity, single element evidence and result layout. | No active caller supplies the pair, allocation map or list evidence. The two operations have separate contracts. Mixed inputs, validation and adapter execution remain open. |
| [Literal context](context.rs) | R2 | The literal selector returns the fields of the only compatible union arm. An unknown discriminant alone cannot rule an arm out. | The arm list and constraints come from the caller. Selection of a physical field layout is outside this proof. |
| [Descriptor closure](transfer.rs) | R3 | Publishing a key or attaching a consumer computes the least closed extension, including cycles and late consumers. Changed inventories notify their readers. | This connects transfer operations to notifications. It assumes stable row IDs, a closed graph and an empty job stack. No proof yet connects all HIR writes to publication. |
| [Return demand](requirements.rs) | R3 | A declared integer width keeps the demand and queue unchanged. Otherwise a request takes the least join. Only strict growth adds a result job, and an existing job stays in place. | MIR supplies the signature and current demand. Delivery to return sites lies beyond the queue. |
| [Dependency routing](requirements.rs) | R2 | Operation revisits depend on the port, visible change, specialization and first-pass position. A change in the parameter-visible shape schedules the input argument. | [The verifier](verify.rs) models `ValueState` as two opaque facts and a demand. MIR constructs the dependencies and the before and after states. |

## Time complexity

For each source i, Qᵢ counts distinct exports and Dᵢ counts distinct consumers. Each export goes to each consumer, giving P = Σᵢ (Qᵢ × Dᵢ) deliveries. Across completed calls, ΔP counts newly enabled deliveries. A counts external calls to `publish` and S counts calls to `subscribe`, including repeated inputs.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Member matching](access.rs) | R3 | A new access reads one log entry per earlier opposite port with the same name or an unresolved name on either side. The batch preserves insertion order. A duplicate reads none. | Counts log reads. Index and deduplication costs depend on the hash tables. |
| [Batch work](transfer.rs) | R3 | For every source, a complete batch reads exactly the increase in its export × consumer product. The batch offers one insertion per seed plus one per read. | The [log adapter](adapters.rs) counts indexed reads. This excludes access matching and reader execution. |
| [Descriptor offers](transfer.rs) | R3 | Export logs receive A + ΔP insertion attempts, including duplicates. An incoming descriptor also visits the local log once. Consumer logs receive S attempts. | Reader fan-out and collection costs are separate. |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. MIR determines how often it presents that dependency. |

The counted accesses total O(A + S + ΔP). From empty rows, a constant bound on exports per source reduces this to O(A + S). The bound excludes frame creation, subscription scans and execution of scheduled bodies.

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Descriptor rows](transfer.rs) | R2 | Each row stores distinct original descriptors, Qᵢ distinct exports and Dᵢ distinct consumers. Values occupy only the export log. | The count covers log entries. Allocated capacity and peak scratch space remain open. |
| [Subscriptions](transfer.rs) | R3 | Each row retains at most one entry per reader. | The initial reader lists are unique. |
| [Pending work](scheduling.rs) | R2 | The queue contains no duplicate reader. | A reader can run again after removal. This bounds queue occupancy, leaving service cost open. |
| [MIR queue](requirements.rs) | R2 | Each pending job and each waiting call occurs once. A pop removes the first job and releases its membership. Calls that wait for an argument come after every pending job, and the queue runs dry only when none is left. | The initial membership set agrees with the queue. A call that waited gets a context. |
| [Weak tables](ephemeron.rs) | R2 | A full table gets room for twice its live entries, in at most eight buckets or four per live entry. | The collector clears the keys of dead entries. A table without insertions keeps its buckets. |

## Mutations

These are checks on the named operations. The last column names the contract expected to fail. They do not measure compiler coverage. *Work only* and *space only* defects verify under `--cfg ignore_work` and `--cfg ignore_space`.

| Owner | Defect | Must fail |
| --- | --- | --- |
| `Selector::answers_other_keys` | Answer no for a recorded reentry | Key overlap |
| `AbsenceStorage::after` | Keep the absences of growing storage | Absent entries |
| `AbsenceStorage::shares` | Share fixed storage that admits different absences | Absent entries |
| `AbsenceStorage::shares` | Keep iterators apart whose collections admit different absences | Absent entries |
| `Absence::beyond` | Admit `undefined` for every element of a tuple | Absent entries |
| `Absence::beyond` | Admit no absence for a source without a fixed length | Absent entries |
| `Property::unresolved` | Return argument keys unchanged | Key projection |
| `Property::unresolved` | Map argument keys to the first index | Key projection |
| `lookup_holder` | Skip a typed array that claims the key or report the receiver in its place | Runtime lookup |
| `Reference::of` | Exchange the target and value of an assignment | HIR references |
| `Transfer::resolve` | Skip the owner or the computed key | Bound members |
| `Reference::expand` | Collapse local owners to the exposed bucket | Bound members |
| `AccessLog::record` | Reverse the two streams or use the same port for both sides | Member matching |
| `Transfer::offer` | Announce a descriptor only when its projection is new | Notifications |
| `Member::bind` | Use the base register as the computed key | Bound members |
| `Reference::storage` | Write to the lookup base instead of the receiver | Bound members |
| `Access::connect` | Connect distinct objects or skip a reader that arrives last | Bound members |
| `Transfer::apply_summary` | Ignore the first matching member | Bound effects |
| `Transfer::record_field` | Register a hyphenated wire spelling unchanged | WIT field names |
| `Transfer::admit` | Treat an absent WIT option as an omitted argument | Argument admission |
| `Transfer::apply` | Skip a call, its second action or one seed | Bound effects |
| `Binding::through` | Lose a directed copy inside a wrapper | Call bindings |
| `Actuals::element_write` | Bind inputs from different scopes | Call bindings |
| `Actuals::element_copy` | Drop an alias or transpose the operands | Call bindings |
| `Transfer::forward` | Connect an earlier consumer to the next call | Element copies |
| `Transfer::publish` | Skip a destination that already has an element | Element copies |
| `Transfer::observe` | Ignore a reader until a value arrives | Element copies |
| `Transfer::list_root` | Use a direct export with different element evidence | Element copies |
| `Context::fields` | Discard the unique match in a union | Literal context |
| `Transfer::offer` | Export the key without projecting it | Descriptor closure |
| `Transfer::offer` | Add a key without queuing a waiting reader | Notifications |
| `Transfer::offer` | Insert each export twice | Descriptor offers, work only |
| `Transfer::publish` | Call `offer` twice in a row for each consumer | Descriptor offers, work only |
| `Transfer::subscribe` | Skip the first existing export | Descriptor closure |
| `Transfer::subscribe` | Insert an existing consumer again | Descriptor offers, work only |
| `Transfer::subscribe` | Insert a new consumer twice | Descriptor offers, work only |
| `Transfer::subscribe` | Read each export twice | Descriptor reads, work only |
| `watch` | Insert a reader that is already present | Subscriptions |
| `Worklist::take` | Leave the head marked after removing it | Reader queue |
| `Queue::request` | Raise the demand without queuing its job | Return demand |
| `Queue::revisit` | Queue the operation at the first-pass cursor | Operation revisits, work only |
| `Queue::revisit` | Ignore a changed demand on a joined promise | Dependency routing |
| `Queue::pop` | Leave the popped job marked as queued | MIR queue |
| `Queue::pop` | Run dry while calls wait | MIR queue |
| `Implementations::visit` | Link the function that the call names instead of the selected one | Specialized helpers |
| `Implementations::visit` | Ignore the functions of earlier entries | Specialized helpers |
| `Implementations::select` | Record the generic helper only | Specialized helpers |
| `Implementations::select` | Redirect the variant to the generic helper | Specialized helpers |
| `Implementations::assign` | Accept a second variant | Specialized helpers |
| `Queue::wait` | Add a call that waits already | MIR queue |
| `ephemeron::buckets` | Leave no room beyond the live entries | Weak tables |
| `Width::join` | Keep the left width when no integer holds both | Monotone updates |
| `Interval::coverage` | Prefer signed integers | Integer coverage |
| `Interval::coverage` | Return the input as its envelope | Integer coverage |
| `Interval::coverage` | Use the unsigned range as the envelope where a signed integer also fits | Integer coverage |
| `Integer::exact_common` | Ignore the left operand’s range | Integer joins |
| `Absence::refine` | Keep all states after a false loose test | Absence tests |
| `TypeTable::collect_field` | Read a different key or reverse the optional flag | Record fields |
| `TypeTable::projected_field` | Lose a read-only or missing alternative | Record fields |
| `TypeTable::join` | Keep only the left input when IDs differ | Alternatives |
| `Bound::join` | Retain disagreeing refinements | Value order |
| `Values::read` | Drop undefined when reading a missing key | Value order |
| `fits_i32` | Accept the next larger exponent | Common bound |
| `TypeTable::combined` | Drop a closed record, function or string alternative | Union representation |
| `Values::layout` | Discard the tagged or shared carrier decision | Union representation |
| `Values::access` | Treat a nonempty input as pending | Boundary policy |
| `Elements::capacity` | Omit the header from the limit | Array capacity |
| `ArrayExtent::dense` | Accept an unknown extent | Dense arrays |
| `StringUnit::extend` | Truncate the total to 32 bits before comparing it | String length |
| `Carrier::select` | Skip cases without a payload | Variant selection |
| `Carrier::project` | Mark every tag as carrying a payload | Payload projection |
| `payload_layouts` | Give every payload the first case index | Payload storage |
| `json_copy::record::project` | Match record fields by position | JSON field plans |
| `Absent::serialized` | Write an undefined field as null | JSON absence |
| `Absent::decode` | Read a numeric marker from the payload | Marker decoding |

## Verification

Run the [Verus crate](verify.rs) from the repository root. It includes production Rust under `cfg(verus_keep_ghost)`. Cargo builds those operations without the annotations. [Trusted adapters](adapters.rs) model collections, binary search, compiler tables, calls and heap reads on a 64-bit host. [CI](../.github/workflows/ci.yml) supplies the [pinned verifier](verus.nix) through `nix shell .#verus -c`.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
