# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests and measurements provide separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, delivery phases, widths, demand and their optional forms. |
| [Integer coverage](numeric.rs) | R2 | Coverage selects the narrowest fitting 8, 16, 32 or 64-bit integer, preferring unsigned for nonnegative intervals. It returns `None` exactly when none fits. The envelope contains the input. Each of its ends is open or the end of an integer range. | MIR widens to the envelope through the checked range join. |
| [Integer joins](numeric.rs) | R2 | `exact_common` returns the least integer range containing both domains when one exists. The wrapping order places `U64` above every integer. | The caller chooses between value preservation and wrapping. |
| [Arithmetic ranges](range.rs) | R2 | The range of a result contains the result of every pair of operands. A divisor that can be zero or negative and a negative shift count leave the result unbounded. | One [law](law.rs) covers the arithmetic operators and shifts: an operation that is monotone in each argument takes its extremes at the corners of the operand ranges. Division, remainder and powers of two are those of `vstd`. |
| [Range joins](range.rs) | R2 | The target of a join contains the values of both ranges. If the value can depend on itself, a growing end moves to the end of an integer range or opens. | MIR states which values can depend on themselves: a parameter, a block argument, a return and a slot. |
| [Range comparisons](range.rs) | R2 | A comparison keeps every value that the range of the other side allows. | A bounded value is never NaN. MIR supplies the comparisons that dominate an operation and revisits it when a side changes. |
| [Rounded ranges](range.rs) | R2 | Integers within 2^53 keep their bounds. An end beyond 2^53 becomes open. | Rounding to a double moves no integer across 2^53. |
| [Integer registers](range.rs) | R2 | For all operands in their ranges, `+`, `-`, `×`, `/`, `%`, `&`, `\|`, `^`, `<<` and `>>` on wrapped operands return the exact result, or its low bits where only those are observed. For a `number`, rounding and a lost sign of zero rule a register out. `None` means that no register holding the operands computes the operation. | Divisors are positive and shift counts nonnegative. `&` needs only its nonnegative mask in the register. MIR supplies the ranges, the preferred register and the observed bits. |
| [Truncated values](range.rs) | R2 | The range of a value whose uses read only its low bits contains the number itself and every form that the register can hold. | MIR tells which uses read only the low bits. Codegen skips the wrapping conversion only for a range within the register. |
| [Register choice](numeric.rs) | R2 | The chosen register holds the whole interval. It also covers the preferred integer or has 64 bits. | MIR prefers the register that the uses ask for. |
| [Held values](carriers.rs) | R2 | A value moves to another register only if that register holds its whole range. A literal whose uses read only its low bits takes their register, and its range keeps the number itself. | MIR supplies the ranges and the demand. |
| [Extremes](range.rs) | R2 | The range of `Math.min` and `Math.max` contains the result of every pair of arguments. | MIR reads an argument that can be NaN as unbounded. |
| [Read bits](range.rs) | R2 | Operands that agree in the read bits give results that agree in the observed bits. | MIR follows the reads backward through a chain of `bigint` operations. |
| [Rise](range.rs) | R2 | No result exceeds its first operand by more than the rise. A sum or difference reaches it. `/`, `%`, `>>` and `&` never exceed a nonnegative operand. | MIR follows an index backward along every path to a length. The requirement tightens by the rise of each operation, and a loop must return with one that is no stronger. |
| [Length walk](slack.rs) | R2 | A claim that an index stays below a length holds before an operation or a comparison whenever the claim it moves to holds after it. A claim that reaches the length holds exactly if it leaves no room above it. | MIR supplies the paths, the rise of each operation and the comparisons. |
| [Object identity](form.rs) | R2 | Two types of one object are the same type. | See [Trusted contracts](#trusted-contracts). |
| [Object layouts](joins.rs) | R2 | Two objects become one by joining their slots. Each slot holds what both objects held in that place. A field that one of them lacks can be absent, and code writes a field if it writes one of them. | The object table decides which objects become one, and passes two layouts of one kind. |
| [Type contents](form.rs) | R1 | The kind of a type determines which values it admits. The type of an object admits that object alone. A union admits what its members admit. | See [Trusted contracts](#trusted-contracts). |
| [Unions](unions.rs) | R2 | A union admits every value of its members and names no other object or function, in one sorted form without repetition. | Scalars, regular expressions and thrown values of one kind merge. |
| [Type joins](joins.rs) | R2 | A join admits every value of both types without converting it, and names no object or function that neither names. A slot that becomes dynamic boxes every object and function that it held. | Termination is not proved. |
| [References](algebra.rs) | R2 | A type is said to hold references exactly if one of its members does. | |
| [Named receivers](../crates/perry-frontend/src/engine/types/algebra.rs) | R2 | The type names every object that the value is or carries. | A value that can be an object without a name has none. |
| [Observed throws](../crates/perry-frontend/src/engine/types/algebra.rs) | R2 | A throw keeps a list or a record as it is unless a dynamic reader marked it. An alternative that such a reader leaves unmarked never gets a layout that a throw keeps, whatever writes follow. | The solver supplies what each dynamic reader can receive. |
| [Absent members](fields.rs) | R2 | Adding absences keeps every value and admits the added states. Removing them reports exactly the named states that the type admits. The rest of the type has none of them, unless it admits every value. A type that is said to have none admits none. | The caller names the states. |
| [List items](unions.rs) | R2 | The item type of a list holds the values of each of its slots, and names no other object. | Every other type has dynamic items. |
| [Copied fields](records.rs) | R2 | A field that a literal copies holds what the source supplies. Where the source can supply nothing, the field also holds what the literal had before, and can be absent if that field could. | The solver lists the fields of the source and tells whether it can be nullish. |
| [Named members](records.rs) | R2 | A read of a member gives what each record holds under that name, and `undefined` for a record that lacks it. It uses a slot only if a record has one. Where a prototype or a write can add the member, the slots never answer `undefined`. A write changes every slot that a read of the member uses. The one slot of a dictionary holds what each of its members holds. | The solver finds the prototypes and writes that can add a member. |
| [Indexed items](unions.rs) | R2 | An index uses the item slot of a layout. Without a slot, the item of a union is read from the boxed value. An item stays unknown only without a type or layout. | The solver supplies the slot. Lowering boxes the receiver. |
| [Union storage](storage.rs) | R2 | A union that is not boxed has one representation for all its objects. Beside a scalar, it is that of a record or of bytes. | The caller boxes symbols, thrown values, iterators with a dynamic view and the instances of classes that reflective code reaches. |
| [Arguments](arguments.rs) | R2 | Each parameter admits every argument that can reach it, before and after a spread, and `undefined` without one. The rest admits every later argument. | The inputs describe the arguments. |
| [Slots](slots.rs) | R2 | Storing a value keeps everything that the slot admits and adds every value that passes the slot's check. A slot that holds no present value checks nothing. | Generated code performs the check. |
| [Stored types](locations.rs) | R2 | A write changes one slot. The slot then holds what it held and the new value, names no other object, and wakes its readers if it changed. | `Facts::set` replaces a type. The solver uses it to box a slot and to type a caught value. |
| [Creation sites](rows.rs) | R2 | A site that has a row keeps it, whichever rows are added later. The location of the objects that an expression creates is part of its row. | The solver reads and fills the contents of a row. |
| [Function ids](function_ids.rs) | R2 | Each id is given out once, whether it names a function of the source or one that the compiler adds. | The caller passes an id of the source as an original. |
| [Absence tests](absence.rs) | R2 | A branch retains exactly the admitted states consistent with its test. Strict tests group omitted values with `undefined`. Loose tests also include `null`. | MIR supplies the input states and the branch outcome. |
| [Functions in blocks](scopes.rs) | R2 | A `var` is an error where a block around it declares its name, except as the plain parameter of a `catch`. A function in a block is also a `var` exactly if a `var` could replace it there and no parameter has its name. | The source stage lists the declarations of the name between the block and its function. |

### Trusted contracts

Verus assumes the contracts in [the adapters](adapters.rs). [CI](../scripts/check-trust.py) rejects one that this table does not name.

| Contracts | Assumption |
| --- | --- |
| `Table::canonical`, `Table::form`, `Table::choices`, `Table::kind`, `Table::ty_slice`, `Table::object_slice`, `Table::bytes`, `Table::numeric` | One type table serves a compilation. The kind, members and spellings of an interned entry never change. |
| `Table::intern_kind`, `Table::type_list`, `Table::intern_properties` | Interning returns what an entry with the given contents leads to. |
| `unique` | Equal kinds share one type. |
| `follows` | A type leads to one type in one step. Both admit the same values, once all merges are done. A type without slots leads to itself, an object leads to an object, and any other type leads to one that differs only in the types of its slots. A union can lead to any type. |
| `Table::callee`, `Table::enter_write` | None: the proofs hold for any result. |
| `Table::link` | The two types name one object from now on. |
| `Table::peer` | The answer is one of the given members, and both types name objects. |
| `Table::link`, `Table::settle` | The list of types to box only grows. |
| `built_in` | The built-in types have the kinds in the constant table that production uses. |
| `sound` | Every interned kind is sound, also those from code outside the checked modules: union members are sorted, distinct and not unions themselves, and property names are distinct. |
| `interned` | Equal spellings share one name. |
| `Facts::mark` | It records the fact and changes no slot. |
| `heap_reads::tag`, `heap_reads::nullish`, `heap_reads::checked`, `heap_reads::local`, `heap_reads::names_view_element`, `heap_reads::prototype` | Lookups change nothing on the heap. A tag tells absent values from live ones, and a prototype has a strictly lower rank than its object. |
| `f64::from_bits`, `integer_literal` | A float literal denotes the integer that conversion reports. |
| `HSet`, `HSet::default`, `HSet::contains`, `HSet::insert`, `HSet::remove` | Sets of indices, keys or jobs. Bit sets and index sets share this contract. |
| `<[T]>::binary_search`, `std::slice::from_ref`, `std::mem::take` | The documented behavior of the standard library. Searched keys have a total order. |

The [model of types](form.rs) names an object by the location that it ends up in. Merges only move objects to that location. A description, a named type, a type parameter, a variant, a timer or a WIT carrier admits values that no other type admits.

### Representation

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Array capacity](native.rs) | R2 | A request succeeds exactly when it fits a signed 32-bit offset after an 8-byte header and rounding to 1,024 bytes. Capacity covers the request and at least doubles when possible. | Slots occupy 8 bytes. The allocator supplies the memory. |
| [Dense arrays](../runtime/abi/src/layout/native.rs) | R2 | The dense lengths and indices are exactly those whose slots fit. Overwrites keep the dense prefix, appends extend it by one, and gaps or `u32::MAX` require another path. Every length and every index that can be written has one 32-bit word, whether its register is signed or not. | The property store supplies the prefix and handles sparse writes to dynamic arrays. |
| [Number keys](keys.rs) | R2 | A write that is said to name no property has a key that is always an array index. If it is said to stay within the elements, dense storage holds every index in the range. | MIR supplies the range. Generated code compares a key that can miss the elements, and the runtime looks up its property. An index beyond the longest dense array throws `RangeError`. |
| [String length](native.rs) | R2 | `prefix + count × width` succeeds exactly through 1,073,741,823 bytes or 536,870,888 UTF-16 units. | Callers supply the spans, repetition count and unit. |
| [Primitive conversion](../crates/perry-mir/src/types/kinds/catalog.rs) | R2 | An operation converts its operand itself only when the kind of the operand rules out methods of the program. | MIR types supply the kind. The members of a value union are tested outside the check. |
| [Variant selection](carrier.rs) | R2 | Selected cases must agree on the present type. The least carrier includes every required absence. Empty cases require `undefined`. | The caller supplies surviving tags, lawful equality and a finite iterator. |
| [Absent elements](absence.rs) | R2 | A pattern admits `undefined` for an element if and only if its source can end before it. | The frontend supplies the position and the length of a tuple. |
| [Payload projection](carrier.rs) | R2 | Projection lists admitted tags in order and preserves whether each carries a payload. | The caller supplies the carrier and cases. |
| [Absence storage](carrier.rs) | R2 | A type takes every absence that its marker or a dynamic present value can hold. The marker comes first. | The caller tells whether the present value is dynamic. |
| [JSON field plans](record.rs) | R2 | Each source field in a successful plan maps to a target by name or tuple index. Every populated slot identifies its source and both types. | Target-only fields, conversions and recursive plans require separate checks. |
| [JSON absence](../crates/perry-mir/src/attrs/absence.rs) | R3 | Schema admission requires every possible marker to have an allowed [serialized form](native.rs). Null survives. Undefined and omitted values yield omission in objects, null in arrays and no text at the root. | The caller supplies the position and marker sets. Codec execution and numeric conversion remain open. |
| [Marker decoding](native.rs) | R2 | Decoding recognizes a marker exactly when its bits match the representation’s encoding. | The encoding comes from `Absent::bits`. Memory access and generated tests remain outside the check. |
| [Slot words](native.rs) | R2 | Two members that share a slot word are equal, whatever bits a number arrives with, and every NaN is one number. Every class of member fits in a value union, whose high half names the class of each boolean and reference. Numbers are quieted wherever their bits could mean another member. | References lie above the markers. WebAssembly arithmetic quiets NaNs. Codegen quiets numbers from the host, and the runtime quiets those from binary views. |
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
| [Substitution](effects.rs) | R2 | A write to a parameter, to the receiver or under a key that the caller chose becomes a write to what the caller passed. A write to an object that the callee created stays in the callee. The passed write touches every object, key and value that the write of the callee touches. | The solver describes the arguments of each call. |
| [Call summaries](effects.rs) | R3 | The writes of a caller cover those of its callees after every addition, in whatever order calls and writes arrive. A write in a later job is one for every caller. No covered write is lost. Linking a call records it and reports every added write and every function whose writes before its return grew. | The solver supplies the calls and the writes of each body. Termination is not proved. |
| [Write limit](effects.rs) | R2 | A summary lists each write to what its caller passes. Unknown code stands for any other write that it leaves out. | |

### Scheduling

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Subscriptions](subscriptions.rs) | R3 | A read registers its reader, including on an absent row, and leaves every other subscription as it is. | Rows start sorted and unique. |
| [Notifications](subscriptions.rs) | R3 | An announcement makes the readers of the fact pending and no others. Only the reader in evaluation stays subscribed. | The solver announces each change. |
| [Quiescence](subscriptions.rs) | R3 | After any history of reads, changes and runs, each reader that is not pending has seen every fact as it is. | The solver forgets what a reader saw before it runs the reader. |
| [Return demand](requirements.rs) | R3 | A declared integer width keeps the demand unchanged. Otherwise a request takes the least join, and growth queues a result job. Queued jobs stay queued. | MIR supplies the signature and current demand. Delivery to return sites lies beyond the queue. |
| [Dependency routing](requirements.rs) | R2 | Operation revisits depend on the port, visible change, specialization and first-pass position. A change in the parameter-visible shape schedules the input argument. | [The verifier](verify.rs) models `ValueState` as two opaque facts and a demand. MIR constructs the dependencies and the before and after states. |

## Time complexity

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. The solver determines how often it presents that dependency. |

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Reader lists](subscriptions.rs) | R2 | Each fact stores at most one entry per reader. | Insertion preserves an initially ordered, duplicate-free list. |
| [MIR queue](requirements.rs) | R2 | Each pending job and each waiting call occurs once. A pop takes one job and releases its membership. Calls that wait for an argument come after every pending job, and the queue runs dry only when none is left. | The initial membership set agrees with the queue. A call that waited gets a context. |
| [Weak tables](ephemeron.rs) | R2 | A full table gets room for twice its live entries, in at most eight buckets or four per live entry. | The collector clears the keys of dead entries. A table without insertions keeps its buckets. |

## Defects

[Each listed defect](../scripts/check-statements.py) must violate a stated contract. A proof script that merely breaks does not count. The list holds past bugs and defects that earlier statements accepted.

## Verification

Run the [Verus crate](verify.rs) from the repository root. It includes production Rust under `cfg(verus_keep_ghost)`. Cargo builds those operations without the annotations. The [trusted contracts](#trusted-contracts) model a 64-bit host. [CI](../.github/workflows/ci.yml) supplies the [pinned verifier](verus.nix) through `nix shell .#verus -c`.

```sh
scripts/check.sh proofs
```
