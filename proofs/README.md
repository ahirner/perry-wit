# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests, mutations and measurements provide separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Stored projections](law.rs) | R1 | Two members of sets that contain only projected values are equal when their projections agree. | Each domain supplies its projection. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, delivery phases, widths, demand and their optional forms. |
| [Integer coverage](numeric.rs) | R2 | Coverage selects the narrowest fitting 8, 16, 32 or 64-bit integer, preferring unsigned for nonnegative intervals. It returns `None` exactly when none fits. The envelope is the largest interval that stays inside every integer range containing the input. | The use of the envelope by MIR widening remains open. |
| [Integer joins](numeric.rs) | R2 | `exact_common` returns the least integer range containing both domains when one exists. The wrapping order places `U64` above every integer. | The caller chooses between value preservation and wrapping. |
| [Record fields](records.rs) | R3 | Pairing matches names, optionality and mutability on equal-length records. Joining passes both field types to the table and rebuilds the record in left-field order. | The [type table](adapters.rs) supplies compatibility, recursive joins and interning. Completeness of pairing assumes distinct names on the right. |
| [Absence tests](absence.rs) | R2 | A branch retains exactly the admitted states consistent with its test. Strict tests group omitted values with `undefined`. Loose tests also include `null`. | MIR supplies the input states and the branch outcome. |

### Representation

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Array capacity](native.rs) | R2 | A request succeeds exactly when it fits a signed 32-bit offset after an 8-byte header and rounding to 1,024 bytes. Capacity covers the request and at least doubles when possible. | Slots occupy 8 or 16 bytes. The allocator supplies the memory. |
| [Dense arrays](../runtime/abi/src/layout/native.rs) | R2 | A known length or last index plus one qualifies exactly when 16-byte slots fit. Unknown extents fail. Overwrites keep the dense prefix, appends extend it by one, and gaps or `u32::MAX` require another path. | The frontend supplies bounds. The property store supplies the prefix and handles sparse writes. |
| [String length](native.rs) | R2 | `prefix + count × width` succeeds exactly through 1,073,741,823 bytes or 536,870,888 UTF-16 units. | Callers supply the spans, repetition count and unit. |
| [Variant selection](carrier.rs) | R2 | Selected cases must agree on the present type. The least carrier includes every required absence. Empty cases require `undefined`. | The caller supplies surviving tags, lawful equality and a finite iterator. |
| [Array keys](arrays.rs) | R2 | An instance key names the element that the caller asks for whenever the storage of the array lets it, and the stored element otherwise. The type that a replaced iterator yields holds for everything the array can store later. For a declared array it is the declared element. | The solver supplies the storage. It counts annotated parameters without functions as declared. |
| [Array placement](arrays.rs) | R2 | A variable or collection entry whose type code gives declares the arrays it holds. An entry type inferred from its arrays leaves them undeclared, so that later writes can widen them. A call unites its argument with the parameter unless one of them is declared, whatever they hold. | The solver tells a given type from an inferred one, unites the locations and keeps an array apart from the arrays inside it. |
| [Array sharing](arrays.rs) | R1 | An array can share element storage with the instance that its key selects, whatever that instance has stored since another array created it. An array filled from a view of another can stand in for it, whatever code stores there later. | The model of storage leaves out nullish and nested elements. |
| [Absent entries](absence.rs) | R2 | Growing storage takes the least type that admits its absences and the written ones. Objects share a type if and only if none of them loses an absence that code writes through it. Iterators only read, so they always share. A pattern admits `undefined` if and only if its source can end before the position. | The storage of `Map` and `Set` entries grows. The solver finds the objects that a write reaches and names the length of a tuple. |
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
| [Direct reads](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | A direct read requires an exact data slot. A conflicting member, overlapping deletion or reconfiguration, prototype change, integrity constraint or reentry blocks it. | The slot index supplies every relevant candidate. |
| [Key projection](../crates/perry-frontend/src/engine/solve/property.rs) | R3 | Projection maps an unresolved argument to `Any`, which covers every name. Concrete keys retain their identity. | Installation and descriptor transfer share this [law](property.rs). Substituting actual arguments happens outside it. |
| [Indirect writes](property.rs) | R3 | Every non-native write to an object records its key, whichever body created the object. A prototype write covers every key. On a possible built-in it also answers prototype questions, which a write to an unknown key does not. A fresh entry announces its row. | The solver supplies the writer, the origins and whether the receiver may be a built-in. The invocation adapter classifies calls. |
| [Installation lookup](property.rs) | R3 | A concrete lookup tests for an overlap in the shared or named row. A prototype question tests the shared row for replaced prototypes. A miss subscribes to the rows it tested. Other queries without a named bucket return true. | The change index starts valid and reader lists start sorted and unique. |
| [Unreported changes](property.rs) | R3 | A body can run without a call edge if it is boxed, a constructor or a host entry. Such a body consults the index about every object that it did not create. Any body consults the index about exposed objects. | The solver supplies the visibility of an object and whether its name is symbolic. |
| [Lasting denials](property.rs) | R3 | A reader with unreported changes that was denied a property or prototype question runs again, at the latest once any guest write answers it. This holds after any history of lookups, publications, runs and retirements. | The solver changes the index and its subscriptions only through these operations. |
| [Method probes](property.rs) | R3 | A match that preserves its origin takes priority over opaque matches. For a residual presence or prototype query without a match, the change index determines the answer. | A match loses its origin when its key names every text or every symbol. The solver supplies candidate rows, traverses prototypes and applies the answer. |
| [Built-in members](property.rs) | R3 | Before a built-in member is used without a lookup, a question is denied that any guest write able to hide the member would answer, whichever of its types the receiver has. Without a name, only a replaced prototype hides it. *Lasting denials* then covers later writes. | The solver supplies for each type whether guest code can reach objects of it. An array with members of its own moves to general storage. The runtime rejects such writes to a promise. A function that replaces a built-in method returns a value of the same type, and the call raises a `TypeError` for another one. Reads in modules that the compiler provides, class instances and ordinary objects that adopt a built-in prototype are outside. |
| [Runtime lookup](holder.rs) | R2 | A readable lookup selects the nearest own entry along the permitted chain. An inherited lookup that misses a numeric key on a typed array stops there and identifies that array. | [Heap reads](adapters.rs) supply ownership and a parent of strictly lower rank. Interpreting an explicit null prototype is part of the adapter. |
| [Receiver labels](holder.rs) | R2 | An error message names the class in the nearest tag that `Runtime lookup` selects, provided that the tag is a string in a data property that code cannot replace through an accessor. No getter runs. | Heap reads supply the kind and attributes of a property. |
| [Receiver alternatives](../crates/perry-frontend/src/engine/types/alternatives.rs) | R2 | A receiver has a property as soon as one of the types that it can have does. | The type table lists the members of a union. The solver supplies the property. |

### Weak references

A row of a weak table consists of weak entries. The first entry decides how long the row lives and the key of the last one finds it. Weak collections use one entry per row. A registration uses three: its registry with the held value, its target and its unregister token.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Weak rows](ephemeron.rs) | R2 | A search returns a row with the key or establishes that none has it. Moving a table keeps exactly its live rows, in order. | [Row views](adapters.rs) address the storage. Between calls the collector only clears entries. |
| [Registrations](ephemeron.rs) | R2 | `unregister` clears exactly the rows of its registry and token, including those that the current checkpoint has yet to visit, and reports whether there were any. A checkpoint visits the rows that it started with once and returns every row whose target is gone while its registry is not. | The runtime carries the position of the checkpoint over to a moved table and adds new rows behind it. |
| [Weak reachability](reach.rs) | R2 | Marking yields the least set with the roots, everything that its objects refer to, and the value of each weak entry whose key it contains. It returns exactly the entries of marked tables whose keys are unreachable. A registry that only its own held value refers to is among them. | The [heap](adapters.rs) supplies strong references and the entries of marked objects. A key outside the collected heap is always alive. |

### Scheduling

A descriptor key pairs a part with a property. A row stores local keys and exports their projections. Projection keeps the part and maps argument properties to `Any`.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Fact addresses](subscriptions.rs) | R2 | Distinct facts select distinct rows, an instance of the shared [key law](law.rs). The kind and row index fit the table’s address space. | The host has 64-bit `usize`. |
| [Subscriptions](subscriptions.rs) | R3 | A read registers the current callback or body, including on an absent row. A projected read marks the current evaluation. Both return the previous delivery phase. Retiring readers removes only those that no longer live, so the others stay current. | Rows start sorted and unique. The caller supplies the active site and fact. |
| [Phased delivery](subscriptions.rs) | R3 | The initial phase requires immediate delivery, later phases queued delivery. An announcement stores the least join of the previous and required delivery and reports whether it notified. | The solver supplies the [execution phase](execution.rs). |
| [Notifications](subscriptions.rs) | R3 | An unphased announcement, or a phase that the stored delivery does not cover, makes all readers pending. Only the active reader stays subscribed. Its current projection triggers a cache clear and outlives every announcement. | Cache equivalence across evaluations remains open. |
| [Reader waves](scheduling.rs) | R2 | Cancellation removes the reader from the live set. Draining returns every live reader once and empties the queue. | The queue starts with coherent marks. The contract covers membership, leaving wave order and callback execution to tests. |
| [Descriptor closure](transfer.rs) | R3 | From a closed graph, publishing a key or attaching a consumer produces the least closed extension, including cycles and late consumers. Readers of changed inventories become pending. | Rows have stable identities and the job stack starts empty. Closure requires every existing consumer to hold its source’s exports. |
| [Return demand](requirements.rs) | R3 | A declared integer width keeps the demand and queue unchanged. Otherwise a request takes the least join. Only strict growth adds a result job, and an existing job stays in place. | MIR supplies the signature and current demand. Delivery to return sites lies beyond the queue. |
| [Entry points](entry.rs) | R2 | A check of what an export can do covers its function, the module initializer and the cleanup job of `FinalizationRegistry`. If one of them can run `process.exit`, every wrapper checks for it before it returns a result. It returns the status of the exit where the caller expects a status and traps otherwise. | Code generation names the three functions and places the check. MIR supplies their effects. |
| [Dependency routing](requirements.rs) | R2 | Operation revisits depend on the port, visible change, specialization and first-pass position. A change in the parameter-visible shape schedules the input argument. | [The verifier](verify.rs) models `ValueState` as two opaque facts and a demand. MIR constructs the dependencies and the before and after states. |

## Time complexity

For each source i, Qᵢ counts distinct exports and Dᵢ counts distinct consumers. Each export goes to each consumer, giving P = Σᵢ (Qᵢ × Dᵢ) deliveries. Across completed calls, ΔP counts newly enabled deliveries. A counts external calls to `publish` and S counts calls to `subscribe`, including repeated inputs.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Descriptor reads](transfer.rs) | R3 | Export and consumer logs together incur ΔP indexed reads. | The [log adapter](adapters.rs) counts each read. Local-key logs incur none. |
| [Descriptor offers](transfer.rs) | R3 | Local-key logs receive A + ΔP insertion attempts, including duplicates. Each distinct local key causes one export attempt. Consumer logs receive S attempts. | Reader fan-out and collection costs are separate. |
| [Cache clears](subscriptions.rs) | R3 | An announcement clears the cache only when the active reader projected the announced row in the current evaluation. Finishing an evaluation changes its number. | Rebuilding cached entries is a separate cost. |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. The solver determines how often it presents that dependency. |
| [Token searches](ephemeron.rs) | R2 | `unregister` reads only the rows whose tokens share a bucket, and each of them once. | Bucket lengths depend on the addresses of the tokens. |

The counted accesses total O(A + S + ΔP). From empty rows, a constant bound on exports per source reduces this to O(A + S). Context creation, imports and reactivation incur separate costs.

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Descriptor rows](transfer.rs) | R2 | Each row stores distinct local keys, Qᵢ distinct exports and Dᵢ distinct consumers. | The count covers log entries. Allocated capacity and peak scratch space remain open. |
| [Subscriptions](subscriptions.rs) | R2 | Each fact stores at most one entry per reader. Retirement leaves entries of live readers only. | Insertion preserves an initially ordered, duplicate-free list. |
| [Reader queue](scheduling.rs) | R2 | Canceled entries never outnumber live readers after insert, cancel or drain. | The bound counts deque entries in a valid queue. Bitmap storage and retained capacity are separate. |
| [MIR queue](requirements.rs) | R2 | Each pending job and each waiting call occurs once. A pop removes the first job and releases its membership. Calls that wait for an argument come after every pending job, and the queue runs dry only when none is left. | The initial membership set agrees with the queue. A call that waited gets a context. |
| [Weak tables](ephemeron.rs) | R3 | A full table moves to one with room for twice its live rows, with at most eight rows or four per live row. The new table can be smaller. | The allocator returns an empty table of the size it gets. A table has at most `u32::MAX / 8` rows, which 4 GiB of memory imply. A table without insertions keeps its size. |

## Mutations

A mutation puts one defect into the function that owns a decision. The last column names the guarantee above that must reject it, or the integration test for a decision outside the proofs. *Work only* and *space only* defects verify under `--cfg ignore_work` and `--cfg ignore_space`.

| Owner | Defect | Must fail |
| --- | --- | --- |
| `Selector::answers_other_keys` | Answer no for a recorded reentry | Key overlap |
| `Changes::probe` | Report a match that preserves its origin as opaque | Method probes |
| `Changes::observes` | Subscribe a miss to the named row only | Installation lookup |
| `Changes::install` | Ignore prototype writes | Indirect writes |
| `Changes::install` | Ignore writes of bodies that the host enters | Indirect writes |
| `Changes::install` | Ignore writes to an object that its writer created | Indirect writes |
| `Changes::install` | Record a replaced prototype of a built-in as a write to an unknown key | Indirect writes |
| `Changes::probe` | Consult the index only after a reentry | Method probes |
| `Changes::probe` | Answer a prototype question from the candidate rows only | Method probes |
| `Change::covers` | Let a write to an unknown key answer prototype questions | Installation lookup |
| `Probe::guarding` | Ask only about the prototype of a built-in that is not an array | Built-in members |
| `Probe::guarding` | Ask nothing without a name | Built-in members |
| `Probe::guarding` | Test a union as a single type | Built-in members |
| `Probe::guarding` | Ask nothing about objects that guest code can reach | Built-in members |
| `Facts::reaches` | Test the reachable prototypes without subscribing | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::mutate` | Leave the prototypes of a written object unmarked | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::presence` | Count the built-in method itself as one that hides it | `lower::tests::nullable_property_guards_follow_control_flow` |
| `Solver::hides_builtin` | Ask in modules that the compiler provides | `node.buffer.conversions` |
| `std_json_instanceof` | Compare the class of the value and ignore its prototype | `object_test::exports_observe_changes_that_other_exports_made` |
| `invoke_replaceable` | Call the built-in without comparing it with the member that the receiver holds | `cases/prototypes.ts` |
| `Solver::may_resolve_natively` | Judge an array by its class only | `object_test::exports_observe_changes_that_other_exports_made` |
| `Ty::array_key` | Keep the element type although the storage is dynamic | Array keys |
| `Ty::array_key` | Name the stored element although the storage admits the other one | Array keys |
| `Ty::array_key` | Mark an undeclared array with a known element type as declared | Array keys |
| `Ty::yielded` | Yield dynamic elements for a declared array | Array keys |
| `Ty::yielded` | Yield the current element of an undeclared array | Array keys |
| `Placement::declares` | Leave the arrays in every collection entry undeclared | Array placement |
| `Placement::declares` | Declare the arrays in entries of an inferred type | Array placement |
| `Alignment::merges` | Unite an undeclared argument with a declared parameter | Array placement |
| `AbsenceStorage::after` | Keep the absences of growing storage | Absent entries |
| `AbsenceStorage::shares` | Share fixed storage that admits different absences | Absent entries |
| `AbsenceStorage::shares` | Keep iterators apart whose collections admit different absences | Absent entries |
| `Absence::beyond` | Admit `undefined` for every element of a tuple | Absent entries |
| `Absence::beyond` | Admit no absence for a source without a fixed length | Absent entries |
| `Body::is_detached` | Count only host entries as bodies without a call edge | Unreported changes |
| `Property::unresolved` | Return argument keys unchanged | Key projection |
| `Property::unresolved` | Map argument keys to the first index | Key projection |
| `Selector::erases_origin` | Treat `Any` as an identified key | Method probes |
| `Changes::record` | Add an entry without announcing its row | Lasting denials |
| `exclusive_data` | Ignore an overlapping deletion | Direct reads |
| `lookup_holder` | Skip a typed array that claims the key or report the receiver in its place | Runtime lookup |
| `string_label` | Accept a tag that code can replace through an accessor | Receiver labels |
| `TypeTable::admits` | Test a union as a single type | Receiver alternatives |
| `EntryPoint::any` | Skip the cleanup job | Entry points |
| `EntryPoint::exit` | Never check in an async component export | Entry points |
| `EntryPoint::exit` | Trap although the caller expects a status | Entry points |
| `lookup_chain` | Stop after the first prototype link | `object_test::property_reads_preserve_identity_effects_and_absence` |
| `opaque_invocation` | Record the reentry as a write of an unknown value to every data key | `component_test::heterogeneous_variants_keep_only_the_active_payload` |
| `Transfer::offer` | Export the key without projecting it | Descriptor closure |
| `Transfer::offer` | Add a key without announcing the inventory | Descriptor closure |
| `Transfer::offer` | Read back a local key | Descriptor reads, work only |
| `Transfer::offer` | Insert each export twice | Descriptor offers, work only |
| `Transfer::publish` | Call `offer` twice in a row for each consumer | Descriptor offers, work only |
| `Transfer::subscribe` | Skip the first existing export | Descriptor closure |
| `Transfer::subscribe` | Insert an existing consumer again | Descriptor offers, work only |
| `Transfer::subscribe` | Insert a new consumer twice | Descriptor offers, work only |
| `Transfer::subscribe` | Read each export twice | Descriptor reads, work only |
| `Subscriptions::announce` | Drop the active reader | Notifications |
| `Subscriptions::announce` | Keep the cache although the active reader projected the row | Notifications |
| `Subscriptions::announce` | Clear the cache whenever the active reader stays subscribed | Cache clears, work only |
| `Subscriptions::announce` | Return from a phased announcement without storing its phase or waking readers | Phased delivery |
| `Subscriptions::announce` | Return without waking readers of a prototype | Notifications |
| `Subscriptions::announce` | Forget the active projection when the stored delivery already covers the phase | Notifications |
| `Execution::delivery` | Queue the initial phase | Phased delivery |
| `Subscriptions::finish_evaluation` | Keep the evaluation number | Cache clears, work only |
| `Fact::key` | Store prototype facts in the origin rows | Fact addresses |
| `insert_reader` | Insert a reader that is already present | Subscriptions, space only |
| `retain_readers` | Drop the last reader | Subscriptions |
| `Subscriptions::retain` | Keep every reader | Subscriptions, space only |
| `Worklist::cancel` | Compact only once every entry is canceled | Reader queue, space only |
| `Worklist::drain` | Return canceled entries | Reader waves |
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
| `Library::fixed_stack_bound` | Follow calls to the generic helper instead of the selected variant | `link::libraries::tests::specialized_calls_share_one_body_and_count_its_stack_frame` |
| `Queue::wait` | Add a call that waits already | MIR queue |
| `ephemeron::capacity` | Leave no room beyond the live rows | Weak tables |
| `Table::adopt` | Move dead rows as well | Weak rows |
| `Table::adopt` | Require as much room as the old table has | Weak tables |
| `Table::next` | End the search at a row with another key | Weak rows |
| `Table::put` | Forget the older rows of the bucket | Weak rows |
| `Table::unregister` | Compare only the token | Registrations |
| `Table::unregister` | Stop after the first match | Registrations |
| `Table::unregister` | Look at every row | Token searches, work only |
| `Table::take` | Leave the returned row in place | Registrations |
| `Table::take` | Return a row whose registry is gone | Registrations |
| `reach` | Return no dead entries | Weak reachability |
| `reach::settle` | Forget an entry whose value is marked although its key is not alive | Weak reachability |
| `reach::settle` | Mark the value before its key is alive | Weak reachability |
| `reach::settle` | Forget an entry without marking its value | Weak reachability |
| `perry_exit` | Leave the outcome of the task open | `command_test::nested_exits_and_uncaught_exceptions_decide_the_command_result` |
| `async_export` | Finish without asking for `process.exit` | `command_test::process_exit_traps_a_library_export_instead_of_returning` |
| `FunctionLowering::op` | Let the caller of an async function that exits continue | `command_test::nested_exits_and_uncaught_exceptions_decide_the_command_result` |
| `deliver_demand` | Deliver no demand to the return sites | `optimization_test::integers::bitwise_operands_compute_in_32_bit_registers` |
| `Width::join` | Keep the left width when no integer holds both | Monotone updates |
| `Interval::coverage` | Prefer signed integers | Integer coverage |
| `Interval::coverage` | Return the input as its envelope | Integer coverage |
| `Interval::coverage` | Use the unsigned range as the envelope where a signed integer also fits | Integer coverage |
| `Integer::exact_common` | Ignore the left operand’s range | Integer joins |
| `Absence::refine` | Keep all states after a false loose test | Absence tests |
| `join_records` | Join the left field type with itself | Record fields |
| `paired_records` | Pair fields that differ in optionality | Record fields |
| `Elements::capacity` | Omit the header from the limit | Array capacity |
| `ArrayExtent::dense` | Accept an unknown extent | Dense arrays |
| `StringUnit::extend` | Truncate the total to 32 bits before comparing it | String length |
| `Carrier::select` | Skip cases without a payload | Variant selection |
| `Carrier::project` | Mark every tag as carrying a payload | Payload projection |
| `payload_layouts` | Give every payload the first case index | Payload storage |
| `json_copy::record::project` | Match record fields by position | JSON field plans |
| `Absent::serialized` | Write an undefined field as null | JSON absence |
| `Absent::decode` | Read a numeric marker from the payload | Marker decoding |
| `heap_operation` | For a variant payload read, pair the storage slots with only the admitted payloads, in order | `component_test::variant_payloads_share_numeric_storage_across_tags` |
| `push_input` | Discard the context type of a written property value | `component_test::named_list_callbacks_preserve_wit_record_fields` |

## Verification

Run the [Verus crate](verify.rs) from the repository root. It includes production Rust under `cfg(verus_keep_ghost)`. Cargo builds those operations without the annotations. [Trusted adapters](adapters.rs) model collections, binary search, compiler tables, calls, heap reads, table rows and marking on a 64-bit host. [CI](../.github/workflows/ci.yml) supplies the [pinned verifier](verus.nix) through `nix shell .#verus -c`.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
