# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests, mutations and measurements provide separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Stored projections](law.rs) | R1 | Two members of sets that contain only projected values are equal when their projections agree. | Each domain supplies its projection. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, delivery phases, widths, demand and their optional forms. |
| [Integer coverage](numeric.rs) | R2 | Coverage selects the narrowest fitting 8, 16, 32 or 64-bit integer, preferring unsigned for nonnegative intervals. It returns `None` exactly when none fits. The envelope is the largest interval that stays inside every integer range containing the input. Its ends are ends of those ranges. | MIR widens to the envelope through the checked range join. |
| [Integer joins](numeric.rs) | R2 | `exact_common` returns the least integer range containing both domains when one exists. The wrapping order places `U64` above every integer. | The caller chooses between value preservation and wrapping. |
| [Arithmetic ranges](range.rs) | R2 | The range of a result contains the result of every pair of operands. For `+`, `-`, `×`, `/`, `<<` and `>>` on bounded operands no smaller range does. `&`, `\|` and `^` stay within every integer range that holds both operands. A divisor that can be zero or negative and a negative shift count leave the result unbounded. | One [law](law.rs) covers the arithmetic operators and shifts: an operation that is monotone in each argument takes its extremes at the corners of the operand ranges. Division, remainder and powers of two are those of `vstd`. |
| [Range joins](range.rs) | R2 | The target of a join contains the values of both ranges. A value that cannot depend on itself keeps the least such range. Any other growing end moves to the end of an integer register or opens. | MIR states which values can depend on themselves: a parameter, a block argument, a return and a slot. |
| [Range comparisons](range.rs) | R2 | A comparison keeps exactly the integers of a bounded value that the range of the other side allows. A side that no value has reached allows none. | A bounded value is never NaN. MIR supplies the comparisons that dominate an operation and revisits it when a side changes. |
| [Rounded ranges](range.rs) | R2 | Integers within 2^53 keep their bounds. An end beyond 2^53 becomes open. | Rounding to a double moves no integer across 2^53. |
| [Integer registers](range.rs) | R2 | For all operands in their ranges, `+`, `-`, `×`, `/`, `%`, `&`, `\|`, `^`, `<<` and `>>` on wrapped operands return the exact result, or its low bits where only those are observed. For a `number`, rounding and a lost sign of zero rule a register out. `None` means that no register holding the operands computes the operation. | Divisors are positive and shift counts nonnegative. `&` needs only its nonnegative mask in the register. MIR supplies the ranges, the preferred register and the observed bits. |
| [Register choice](numeric.rs) | R2 | The chosen register holds the whole interval. It also covers the preferred integer whenever some register covers both. `None` means that no register holds the interval. | MIR prefers the register that the uses ask for. |
| [Extremes](range.rs) | R2 | The range of `Math.min` and `Math.max` contains the result of every pair of arguments, and each of its ends is an end of an argument. | MIR reads an argument that can be NaN as unbounded. |
| [Read bits](range.rs) | R2 | Operands that agree in the read bits give results that agree in the observed bits. `&` with a nonnegative mask reads no more bits than the mask has. `/`, `%`, `>>` and a shift count read every bit. | MIR follows the reads backward through a chain of `bigint` operations. |
| [Rise](range.rs) | R2 | No result exceeds its first operand by more than the rise. A sum or difference reaches it. `/`, `%`, `>>` and `&` never exceed a nonnegative operand. | MIR follows an index backward along every path to a length. The requirement tightens by the rise of each operation, and a loop must return with one that is no stronger. |
| [Length walk](slack.rs) | R2 | A claim that an index stays below a length holds before an operation or a comparison whenever the claim it moves to holds after it. A claim that reaches the length holds exactly if it leaves no room above it. | MIR supplies the paths, the rise of each operation and the comparisons. |
| [Object identity](form.rs) | R2 | Two types of one object are the same type. | See [Trusted contracts](#trusted-contracts). |
| [Object layouts](joins.rs) | R2 | Two objects become one by joining their slots. Each slot holds what both objects held in that place. A field that one of them lacks can be absent, and code writes a field if it writes one of them. | The object table decides which objects become one, and passes two layouts of one kind. |
| [Type contents](form.rs) | R1 | The kind of a type determines which values it admits. The type of an object admits that object alone. A union admits what its members admit. | See [Trusted contracts](#trusted-contracts). |
| [Unions](unions.rs) | R2 | A union admits every value of its members and names no other object or function, in one sorted form without repetition. A union of absences and types that list their functions lists its functions as well. It becomes dynamic only if a member is, or if it has more than 256 members and one is neither a function nor an absence. | Scalars, regular expressions and thrown values of one kind merge. |
| [Type joins](joins.rs) | R2 | A join admits every value of both types without converting it, and names no object or function that neither names. A slot that becomes dynamic boxes every object and function that it held. | Termination is not proved. |
| [Type summary](algebra.rs) | R2 | The summary of a type reports exactly whether it holds references and whether it lists functions. | |
| [Named receivers](../crates/perry-frontend/src/engine/types/algebra.rs) | R2 | The type names every object that the value is or carries. | A value that can be an object without a name has none. |
| [Observed throws](../crates/perry-frontend/src/engine/types/algebra.rs) | R2 | A throw keeps a list or a record as it is unless a dynamic reader marked it. An alternative that such a reader leaves unmarked never gets a layout that a throw keeps, whatever writes follow. | The solver supplies what each dynamic reader can receive. |
| [Absent members](fields.rs) | R2 | Adding absences keeps every value and admits the added states. Removing them reports exactly the named states that the type admits. The rest of the type has none of them, unless it admits every value. A type that is said to have none admits none. | The caller names the states. |
| [List items](unions.rs) | R2 | The item type of a list holds the values of each of its slots, and names no other object. | Every other type has dynamic items. |
| [Copied fields](records.rs) | R2 | A field that a literal copies holds what the source supplies. Where the source can supply nothing, the field also holds what the literal had before, and can be absent exactly if that field could. | The solver lists the fields of the source and tells whether it can be nullish. |
| [Named members](records.rs) | R2 | A read of a member gives what each record holds under that name, and `undefined` for a record that lacks it. It uses a slot only if a record has one. Where a prototype or a write can add the member, the slots never answer `undefined`. A write changes every slot that a read of the member uses, and no slot of another member. The one slot of a dictionary holds what each of its members holds. | The solver finds the prototypes and writes that can add a member. |
| [Indexed items](unions.rs) | R2 | An index uses the item slot of a layout, or else the boxed form of the value. The item of a union always has a type. That of another value stays unknown only without a type or layout, or if the value is a built-in object. | The solver supplies the slot. Lowering boxes the receiver. |
| [Union storage](storage.rs) | R2 | A union is boxed exactly when no native representation holds its members. One holds them if it is that of all their objects and, beside a scalar, that of a record or of bytes. | The caller boxes symbols, thrown values, iterators with a dynamic view and the instances of classes that reflective code reaches. |
| [Arguments](arguments.rs) | R2 | Each parameter admits every argument that can reach it, before and after a spread, and `undefined` without one. The rest admits every later argument. | The inputs describe the arguments. |
| [Slots](slots.rs) | R2 | Storing a value keeps everything that the slot admits and adds every value that passes the slot's check. A slot that holds no present value checks nothing. | Generated code performs the check. |
| [Stored types](locations.rs) | R2 | A write changes one slot. The slot then holds what it held and the new value, names no other object, and wakes its readers if it changed. | `Facts::set` replaces a type. The solver uses it to box a slot and to type a caught value. |
| [Creation sites](rows.rs) | R2 | A site that has a row keeps it, whichever rows are added later. The location of the objects that an expression creates is part of its row. | The solver reads and fills the contents of a row. |
| [Function ids](function_ids.rs) | R2 | Each id is given out once, whether it names a function of the source or one that the compiler adds. | The caller passes an id of the source as an original. |
| [Absence tests](absence.rs) | R2 | A branch retains exactly the admitted states consistent with its test. Strict tests group omitted values with `undefined`. Loose tests also include `null`. | MIR supplies the input states and the branch outcome. |

### Trusted contracts

Verus assumes the contracts in [the adapters](adapters.rs). [CI](../scripts/check-trust.py) rejects one that this table does not name.

| Contracts | Assumption |
| --- | --- |
| `Table::canonical`, `Table::form`, `Table::choices`, `Table::kind`, `Table::ty_slice`, `Table::object_slice`, `Table::bytes`, `Table::numeric` | One type table serves a compilation. The kind, members and spellings of an interned entry never change. |
| `Table::intern_kind`, `Table::type_list`, `Table::intern_properties` | Interning returns what an entry with the given contents leads to. |
| `unique` | Equal kinds share one type. |
| `follows` | A type leads to one type in one step. Both admit the same values, once all merges are done. A type without slots leads to itself, an object leads to an object, and any other type leads to one that differs only in the types of its slots. A union can lead to any type. |
| `Table::callee` | An object is one function from its creation on, or never a function. |
| `Table::link` | The two types name one object from now on. |
| `Table::peer` | The answer is one of the given members, and both types name objects. |
| `Table::link`, `Table::settle` | The list of types to box only grows. |
| `built_in` | The built-in types have the kinds in the constant table that production uses. |
| `sound` | Every interned kind is sound, also those from code outside the checked modules: union members are sorted, distinct and not unions themselves, and property names are distinct. |
| `interned` | Equal spellings share one name. |
| `Table::intern_symbol` | The name is spelled like the text of the literal type. |
| `Table::enter_write` | None: the proofs hold for any result. |
| `Facts::mark` | It records the fact and changes no slot. |
| `lowering::Value`, `lowering::FunctionBuilder`, `lowering::FunctionBuilder::view` | A view of a value under another type refers to the same object. |
| `heap_reads::tag`, `heap_reads::nullish`, `heap_reads::checked`, `heap_reads::local`, `heap_reads::names_view_element`, `heap_reads::prototype` | Lookups change nothing on the heap. A tag tells absent values from live ones, and a prototype has a strictly lower rank than its object. |
| `f64::from_bits`, `integer_literal` | A float literal denotes the integer that conversion reports. |
| `BitSet`, `BitSet::default`, `BitSet::contains`, `BitSet::insert`, `BitSet::remove`, `HSet`, `HSet::default`, `HSet::insert`, `HSet::remove`, `IndexSet`, `IndexSet::insert` | Sets of indices or keys. |
| `<[T]>::binary_search`, `std::slice::from_ref`, `std::mem::take` | The documented behavior of the standard library. Searched keys have a total order. |

The [model of types](form.rs) names an object by the location that it ends up in. Merges only move objects to that location. A description, a named type, a type parameter, a variant, a timer or a WIT carrier admits values that no other type admits.

### Representation

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Array capacity](native.rs) | R2 | A request succeeds exactly when it fits a signed 32-bit offset after an 8-byte header and rounding to 1,024 bytes. Capacity covers the request and at least doubles when possible. | Slots occupy 8 bytes. The allocator supplies the memory. |
| [Dense arrays](../runtime/abi/src/layout/native.rs) | R2 | The dense lengths and indices are exactly those whose slots fit. Overwrites keep the dense prefix, appends extend it by one, and gaps or `u32::MAX` require another path. Every length and every index that can be written has one 32-bit word, whether its register is signed or not. | The property store supplies the prefix and handles sparse writes to dynamic arrays. |
| [Number keys](keys.rs) | R2 | A write can name a property exactly when the range of its key contains a number that is no array index. It stays within the elements exactly when dense storage holds every index in the range. | MIR supplies the range. Generated code compares a key that can miss the elements, and the runtime looks up its property. An index beyond the longest dense array throws `RangeError`. |
| [String length](native.rs) | R2 | `prefix + count × width` succeeds exactly through 1,073,741,823 bytes or 536,870,888 UTF-16 units. | Callers supply the spans, repetition count and unit. |
| [Primitive conversion](../crates/perry-mir/src/types/kinds/catalog.rs) | R2 | An operation converts its operand itself only when the kind of the operand rules out methods of the program. | MIR types supply the kind. The members of a value union are tested outside the check. |
| [Variant selection](carrier.rs) | R2 | Selected cases must agree on the present type. The least carrier includes every required absence. Empty cases require `undefined`. | The caller supplies surviving tags, lawful equality and a finite iterator. |
| [Absent elements](absence.rs) | R2 | A pattern admits `undefined` for an element if and only if its source can end before it. | The frontend supplies the position and the length of a tuple. |
| [Payload projection](carrier.rs) | R2 | Projection lists admitted tags in order and preserves whether each carries a payload. | The caller supplies the carrier and cases. |
| [Absence storage](carrier.rs) | R2 | A type takes every absence that its marker or a dynamic present value can hold. The marker comes first. | The caller tells whether the present value is dynamic. |
| [JSON field plans](record.rs) | R2 | Each source field in a successful plan maps to a target by name or tuple index. Every populated slot identifies its source and both types. | Target-only fields, conversions and recursive plans require separate checks. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | Schema admission requires every possible marker to have an allowed [serialized form](native.rs). Null survives. Undefined and omitted values yield omission in objects, null in arrays and no text at the root. | The caller supplies the position and marker sets. Codec execution and numeric conversion remain open. |
| [Marker decoding](native.rs) | R2 | Decoding recognizes a marker exactly when its bits match the representation’s encoding. | The encoding comes from `Absent::bits`. Memory access and generated tests remain outside the check. |
| [Slot words](native.rs) | R2 | Two members that share a slot word are equal, whatever bits a number arrives with, and every NaN is one number. Every member fits in a value union, whose high half names the class of each boolean and reference. Numbers are quieted exactly where their bits could mean another member. | References lie above the markers. WebAssembly arithmetic quiets NaNs. Codegen quiets numbers from the host, and the runtime quiets those from binary views. |
| [Specialized helpers](implementations.rs) | R2 | Calls to a helper and to its selected variant link one function, also across entries. A second variant for the same helper or a variant of a variant fails. | The linker collects the calls. Relocation and stack bounds apply the same selection outside the check. |

### Property observations

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Array indices](index.rs) | R2 | A key names an array index exactly when it is the decimal spelling of a number below 2^32 − 1. No key names two indices. | Whether another key names a number follows from converting it to a number and back, which the runtime does outside the check. |
| [Key overlap](property.rs) | R2 | Two keys overlap whenever both can name the same member of an object. An entry of a collection has no name in common with a property. | The [name adapter](adapters.rs) supplies interned spellings and numeric names. |
| [Decisive edits](property.rs) | R2 | An edit answers a question about an object whenever it can change the answer. The questions ask for a member, an overwritten value, the prototype, a hole, attributes and an accessor. | The law states what each kind of edit can do to an object. The solver classifies the writes of the program. |
| [Storage needs](property.rs) | R2 | Storage that meets the needs of an edit still describes the object after it. A tuple holds plain items up to its length, a dictionary plain members under texts. Joined needs cover both sides. | A parsed list has no undeclared members. |
| [Reshaped layouts](property.rs) | R2 | A layout is replaced exactly if it falls short of the needs, and by one that meets them. | The solver moves the contents of the slots. |
| [Recorded edits](property.rs) | R3 | Recording an edit adds that edit alone. Unless it was known, every reader of its key becomes pending. | The solver tells which objects the edit can concern. |
| [Denied questions](property.rs) | R3 | A denial covers every edit recorded so far. The reader subscribes to every later edit that could change it. | The solver asks about the objects that the reader can hold. |
| [Runtime lookup](holder.rs) | R2 | A readable lookup selects the nearest own entry along the permitted chain. An inherited lookup that misses a numeric key on a typed array stops there and identifies that array. | [Heap reads](adapters.rs) supply ownership and a parent of strictly lower rank. Interpreting an explicit null prototype is part of the adapter. |

### Call effects

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Substitution](effects.rs) | R2 | A write to a parameter, to the receiver or under a key that the caller chose becomes a write to what the caller passed. A write to an object that the callee created stays in the callee. | The solver describes the arguments of each call. |
| [Call summaries](effects.rs) | R3 | The writes of a caller cover those of its callees after every addition, in whatever order calls and writes arrive. A write in a later job is one for every caller. No covered write is lost. | The solver supplies the calls and the writes of each body. Termination is not proved. |
| [Write limit](effects.rs) | R2 | A summary lists each write to what its caller passes. Unknown code stands for any other write that it leaves out. | |

### Scheduling

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Fact addresses](subscriptions.rs) | R2 | Distinct facts select distinct rows. The kind and row index fit the table’s address space. | The host has 64-bit `usize`. |
| [Subscriptions](subscriptions.rs) | R3 | A read registers its reader, including on an absent row, and leaves every other subscription as it is. | Rows start sorted and unique. |
| [Notifications](subscriptions.rs) | R3 | An announcement makes the readers of the fact pending and no others. Only the reader in evaluation stays subscribed. | The solver announces each change. |
| [Quiescence](subscriptions.rs) | R3 | After any history of reads, changes and runs, each reader that is not pending has seen every fact as it is. | The solver forgets what a reader saw before it runs the reader. |
| [Return demand](requirements.rs) | R3 | A declared integer width keeps the demand and queue unchanged. Otherwise a request takes the least join. Only strict growth adds a result job, and an existing job stays in place. | MIR supplies the signature and current demand. Delivery to return sites lies beyond the queue. |
| [Dependency routing](requirements.rs) | R2 | Operation revisits depend on the port, visible change, specialization and first-pass position. A change in the parameter-visible shape schedules the input argument. | [The verifier](verify.rs) models `ValueState` as two opaque facts and a demand. MIR constructs the dependencies and the before and after states. |

## Time complexity

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. The solver determines how often it presents that dependency. |

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Reader lists](subscriptions.rs) | R2 | Each fact stores at most one entry per reader. | Insertion preserves an initially ordered, duplicate-free list. |
| [MIR queue](requirements.rs) | R2 | Each pending job and each waiting call occurs once. A pop removes the first job and releases its membership. Calls that wait for an argument come after every pending job, and the queue runs dry only when none is left. | The initial membership set agrees with the queue. A call that waited gets a context. |
| [Weak tables](ephemeron.rs) | R2 | A full table gets room for twice its live entries, in at most eight buckets or four per live entry. | The collector clears the keys of dead entries. A table without insertions keeps its buckets. |

## Mutations

A mutation puts one defect into the function that owns a decision. The last column names the guarantee above that must reject it, or the integration test for a decision outside the proofs. *Work only* and *space only* defects verify under `--cfg ignore_work` and `--cfg ignore_space`.

| Owner | Defect | Must fail |
| --- | --- | --- |
| `Probe::answered_by` | Leave a replaced prototype, a deletion, an attribute or an undeclared member out of the answers | Decisive edits |
| `Probe::answered_by` | Take a hole for a deletion of all items only | Decisive edits |
| `Property::overlaps` | Keep a text key apart from the items, or a numeric name apart from the elements | Key overlap |
| `filed` | File an argument key under the items, or a prototype as a value | Decisive edits |
| `Needs::of` | Let a write under any name or at an item past the end keep a tuple | Storage needs |
| `Needs::of` | Let the deletion of an item keep a tuple | Storage needs |
| `Needs::of` | Let a symbol key or an integrity level keep a dictionary | Storage needs |
| `Needs::join` | Keep the properties of the left side | Storage needs |
| `Needs::reshaped` | Turn a tuple that is long enough into a list | Reshaped layouts |
| `Needs::reshaped` | Keep a dictionary that needs properties | Reshaped layouts |
| `Reach::includes` | Ignore the edits of named objects, or those of dynamic code | Denied questions |
| `Edits::answer` | Search the row of the name only | Denied questions |
| `Edits::answer` | Subscribe to the shared row only, or to none for a question without a name | Denied questions |
| `Edits::record` | Wake the readers of the key only, or those of all edits only | Recorded edits |
| `Edits::record` | Take an edit for known if its key is | Recorded edits |
| `Call::import` | Keep the callee’s place, key or value for an argument | Substitution |
| `Call::import` | Pass on a write to an object that the callee created | Substitution |
| `Call::forward` | Forget that the call runs in a later job | Call summaries |
| `Effects::link` | Ignore what the callee writes already, or its writes in later jobs | Call summaries |
| `Effects::attach` | Leave the call out of the callee’s callers | Call summaries |
| `Effects::add` | Tell no caller | Call summaries |
| `Effects::add` | Tell the callers of the write although unknown code stands for it | Call summaries |
| `Summary::insert` | Let unknown code stand for a write to a parameter | Write limit |
| `Writes::covers` | Take a write to a parameter for covered by unknown code | Write limit |
| `Fact::key` | Store the edits of an object in the row of its type | Fact addresses |
| `insert_reader` | Append the reader without sorting | Reader lists |
| `Subscriptions::read` | Skip a reader because another one read the fact last | Subscriptions |
| `Subscriptions::announce` | Drop the reader in evaluation, or keep every reader | Notifications |
| `Subscriptions::announce` | Leave the readers out of the pending ones | Notifications |
| `Solver::override_builtin` | Record no member of a class that extends a built-in class | `object_test::property_reads_preserve_identity_effects_and_absence` |
| `Solver::closed_object` | Create another object for an empty literal that has one | `object_test::property_reads_preserve_identity_effects_and_absence` |
| `TypeTable::receivers` | Name only the thrown value and not the object that it carries | Named receivers |
| `Solver::box_parts` | Leave a regular expression that dynamic code holds unexposed | `ecma.command.prototypes` |
| `Solver::iteration_of` | Iterate a caught value natively, or read no protocol of an iterator that dynamic code holds | `ecma.command.protocols` |
| `Solver::plan_gained` | Drop a field that an edit added before the value leaves the component | `component_test::properties_outside_a_layout_reach_the_host` |
| `FunctionBuilder::timer` | Reject a signal of unknown type | `ecma.command.web` |
| `TypeTable::can_be_thrown_as_is` | Leave out tuples | Observed throws |
| `ValueKind::converts_natively` | Convert a value union or a caught value natively | Primitive conversion |
| `Solver::hides_builtin` | Ask in modules that the compiler provides | `node.buffer.conversions` |
| `std_json_instanceof` | Compare the class of the value and ignore its prototype | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::eval_method_call` | Call the method of a class although the program assigns a property of that name to an instance | `cases/prototypes.ts` |
| `Solver::construct_class` | Keep the type arguments of a class that dynamic code reaches | `cases/prototypes.ts` |
| `invoke_replaceable` | Call the built-in without comparing it with the member that the receiver holds | `cases/prototypes.ts` |
| `Solver::request_instance` | Keep the arguments of a found instance apart from those of its parameters | `cases/text.ts` |
| `Solver::request_instance` | Specialize for each empty list | `diagnostics_test::inference::generic_specialization_budget_is_per_function` |
| `Ty::absence` | Name no absence | Absent members |
| `sift` | Keep every member | Absent members |
| `placed` | Let a slot without a present value check a dynamic value | Slots |
| `Solver::fixes_slot` | Let `never` or `null` fix the layout of a slot | `cases/narrowing.ts` |
| `Absence::beyond` | Admit `undefined` for every element of a tuple | Absent elements |
| `Absence::beyond` | Admit no absence for a source without a fixed length | Absent elements |
| `lookup_holder` | Skip a typed array that claims the key or report the receiver in its place | Runtime lookup |
| `Queue::request` | Raise the demand without queuing its job | Return demand |
| `Queue::revisit` | Queue the operation at the first-pass cursor | Operation revisits, work only |
| `Queue::revisit` | Ignore a changed demand on a joined promise | Dependency routing |
| `Queue::pop` | Leave the popped job marked as queued | MIR queue |
| `Queue::pop` | Run dry while calls wait | MIR queue |
| `Implementations::visit` | Link the function that the call names instead of the selected one | Specialized helpers |
| `Implementations::visit` | Ignore the functions of earlier entries | Specialized helpers |
| `Implementations::select` | Record the generic helper only | Specialized helpers |
| `Implementations::select` | Redirect the variant to the generic helper | Specialized helpers |
| `Implementations::admits` | Accept a second variant | Specialized helpers |
| `Library::fixed_stack_bound` | Follow calls to the generic helper instead of the selected variant | `link::libraries::tests::specialized_calls_share_one_body_and_count_its_stack_frame` |
| `Queue::wait` | Add a call that waits already | MIR queue |
| `ephemeron::buckets` | Leave no room beyond the live entries | Weak tables |
| `deliver_demand` | Deliver no demand to the return sites | `optimization_test::integers::bitwise_operands_compute_in_32_bit_registers` |
| `Width::join` | Keep the left width when no integer holds both | Monotone updates |
| `Interval::coverage` | Prefer signed integers | Integer coverage |
| `Interval::coverage` | Return the input as its envelope | Integer coverage |
| `Interval::coverage` | Use the unsigned range as the envelope where a signed integer also fits | Integer coverage |
| `Integer::exact_common` | Ignore the left operand’s range | Integer joins |
| `Operator::hull` | Join two opposite corners only | Arithmetic ranges |
| `Operator::corner` | Accept an infinite dividend of `/` | Arithmetic ranges |
| `Operator::corner` | Accept the divisor zero | Arithmetic ranges |
| `Operator::corner` | Truncate the quotient of `>>` toward zero | Arithmetic ranges |
| `Operator::bits` | Keep the smaller magnitude for `^` | Arithmetic ranges |
| `Range::below` | Ignore the limit | Range comparisons |
| `Range::below` | Keep the values below a limit that nothing has reached | Range comparisons |
| `Range::widen` | Keep a lower end that the next value passes | Range joins |
| `Range::widen` | Stop between the ends of the registers | Range joins |
| `Operator::register` | Accept a `number` beyond 2^53 | Integer registers |
| `Operator::register` | Truncate the operands of `%` | Integer registers |
| `Operator::register` | Ignore the operands of `%` and hold its results only | Integer registers |
| `Operator::register` | Return no register where the operands need a wider one | Integer registers |
| `Interval::register` | Stop before `u64` | Register choice |
| `Interval::register` | Ignore the preferred integer | Register choice |
| `Operator::read_bits` | Read only the low bits of the left operand of `>>` | Read bits |
| `Operator::read_bits` | Accept a mask that can be negative | Read bits |
| `Operator::read_bits` | Treat an operand of `\|` as a mask | Read bits |
| `Operator::rise` | Take the largest subtrahend | Rise |
| `Operator::rise` | Never report a fall | Rise |
| `Operator::rise` | Accept a negative first operand of `/` | Rise |
| `Slack::implies` | Accept a stronger claim | Length walk |
| `Slack::before_rise` | Loosen the claim by the rise | Length walk |
| `Slack::before_order` | Loosen a claim that is not strict | Length walk |
| `Slack::admits_length` | Exclude the length itself | Length walk |
| `Range::extreme` | Take the outer end of both ranges | Extremes |
| `filled` | Leave the upper half of a word unfilled | Read bits |
| `Operator::may_return_negative_zero` | Test the sign of the left factor only | Integer registers |
| `Absence::refine` | Keep all states after a false loose test | Absence tests |
| `Carrier::holder` | Ask only the marker of an optional dynamic value | Absence storage |
| `immediate` | Join a 32-bit integer and another number as a 32-bit integer | Type joins |
| `immediate` | Keep one boolean or string literal for both | Type joins |
| `immediate` | Join two string literals as a string, or leave a literal next to a string | Type joins |
| `TypeTable::join` | Keep the left type for two objects | Type joins |
| `TypeTable::grow` | Forget to box what the slot held | Type joins |
| `TypeTable::outgrow` | Box objects only | Type joins |
| `TypeTable::join_layouts` | Keep the left element, drop the first tuple or drop the entry type of one dictionary | Object layouts |
| `TypeTable::join_items` | Keep the last item | Object layouts |
| `TypeTable::join_each` | Join a slot with itself | Object layouts |
| `boxed_reason` | Reduce a dynamic reason to `null` | Type joins |
| `TypeTable::contents` | Ignore functions, or report the last member only | Type summary |
| `parameters` | Take the inputs after a spread for one argument each | Arguments |
| `TypeTable::read_field` | Answer with a slot that no record has | Named members |
| `TypeTable::read_field` | Take a slot of one record although a prototype can add the member to another | Named members |
| `TypeTable::copied_field` | Take the copied field alone | Copied fields |
| `reduce` | Drop a member that is one object with another without merging them | Unions |
| `reduce` | Count functions as objects | Unions |
| `Merged::absorb` | Drop a scalar or keep the first thrown value only | Unions |
| `Merged::restore` | Omit the regular expressions | Unions |
| `add` | Append without sorting | Unions |
| `placed` | Keep the slot for every value | Slots |
| `placed` | Check a value that reaches a slot of objects | Slots |
| `placed` | Check a value that reaches a slot of absences only | Slots |
| `Facts::join` | Drop the old type or report no change | Stored types |
| `Facts::write` | Announce nothing | Stored types |
| `Facts::settle` | Settle a slot that already holds a type | Stored types |
| `TypeTable::settle` | Store a layout without joining it | `cases/accumulator.ts` |
| `Solver::realize` | Leave an iterator without a location | `ecma.collection.iterators` |
| `Solver::share_slots` | Leave the collection unchanged | `cases/inferred_arrays.ts` |
| `Solver::eval_static_call` | Leave a resolved function unconverted | `cases/async_iteration.ts` |
| `Dictionary::set` | Append a row for a key that the dictionary has | `cases/inferred_dictionaries.ts` |
| `Dictionary::remove` | Ignore the deletion | `cases/inferred_dictionaries.ts` |
| `TypeTable::element` | Report no items for a tuple | List items |
| `TypeTable::item` | Leave the item of a union unknown | Indexed items |
| `TyKind::storage` | Name no storage for a map, a regular expression or a timer | Union storage |
| `TyKind::storage` | Store two tuples alike | Union storage |
| `TyKind::storage` | Name no storage for a function, a promise, an iterator or a class instance | Union storage |
| `reduce` | Make a promise beside another value dynamic, or 256 objects | Unions |
| `TypeTable::shared_storage` | Keep a list beside a scalar, or box bytes beside a string | Union storage |
| `with_absences` | Omit `null` when both states are added | Absent members |
| `TypeTable::partition_absences` | Report only the last removed state | Absent members |
| `TypeTable::join_fields` | Join a field with itself or drop a field that only the right record has | Object layouts |
| `TypeTable::join_fields` | Let a joined field be absent only if both can, or be read-only if one is | Object layouts |
| `TypeTable::join_fields` | Require a field that one record lacks | Object layouts |
| `dense_indices` | Count the longest length as an index | Dense arrays, Number keys |
| `byte_lengths` | Admit the word of -1 | Dense arrays |
| `largest_allocation` | Ignore the header | Array capacity |
| `array_index` | Accept a leading zero | Array indices |
| `array_index` | Count `u32::MAX` as an array index | Array indices |
| `ArrayKeys::within` | Ignore the lower end of the key range | Number keys |
| `ArrayKeys::within` | Count `u32::MAX` as an array index | Number keys |
| `ArrayKeys::within` | Treat an unknown key as an array index | Number keys |
| `StringUnit::extend` | Truncate the total to 32 bits before comparing it | String length |
| `Carrier::select` | Skip cases without a payload | Variant selection |
| `Carrier::project` | Mark every tag as carrying a payload | Payload projection |
| `json_copy::record::project` | Match record fields by position | JSON field plans |
| `Absent::serialized` | Write an undefined field as null | JSON absence |
| `Absent::decode` | Compare only the low word of a double | Marker decoding |
| `member_head` | Give strings the head of bigints | Slot words |
| `FIRST_HEAD` | Start the heads at the absence markers | Slot words |
| `Repr::marks_numbers` | Trust the numbers in optional slots | Slot words |
| `Repr::marks_numbers` | Quiet numbers that share no slot | Slot words |
| `FunctionLowering::lower_sum` | Encode the payload of a case that never occurs | `import_test::typed_imports_preserve_results_bytes_and_module_initialization` |
| `heap_operation` | For a variant payload read, pair the storage slots with only the admitted payloads, in order | `component_test::variant_payloads_share_numeric_storage_across_tags` |
| `push_input` | Discard the context type of a written property value | `component_test::named_list_callbacks_preserve_wit_record_fields` |

## Verification

Run the [Verus crate](verify.rs) from the repository root. It includes production Rust under `cfg(verus_keep_ghost)`. Cargo builds those operations without the annotations. The [trusted contracts](#trusted-contracts) model a 64-bit host. [CI](../.github/workflows/ci.yml) supplies the [pinned verifier](verus.nix) through `nix shell .#verus -c`.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
