# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Each level applies to one claim. Tests, mutations and measurements provide separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Least joins](law.rs) | R1 | A least upper bound equals one operand exactly when that operand covers the other. | Each domain supplies a partial order. |
| [Stored projections](law.rs) | R1 | Two members of sets that contain only projected values are equal when their projections agree. | Each domain supplies its projection. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | `is_subset_of` tests the order. `advance` stores the least join and reports whether the value changed. | Checked instances include intervals, integers, absence, delivery phases, widths, demand and their optional forms. |
| [Word conversions](word.rs) | R2 | For every integer in the given interval, the selected saturation and wrap give its low 32 bits. Missing bounds require full conversion. | Assumes valid integral bounds. Floating-point reduction, operand annotations and Wasm emission remain open. |
| [Word operands](word.rs) | R2 | Each operand of an operation keeps the low 32 bits for its own interval. A missing interval gives full conversion. | MIR supplies the intervals of the final program. |
| [Shared bodies](routing.rs) | R2 | Only a private function that no asynchronous call uses gives way to an equal one. Every call then names a function that stays, and a function goes only if no call names it. | MIR supplies the calls, their visibility and the comparison of two bodies. |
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
| `Invocation::runs_natively`, `Invocation::boxed` | The answer depends only on the invocation and on whether the runtime owns the caller. |
| `lowering::Value`, `lowering::FunctionBuilder`, `lowering::FunctionBuilder::view` | A view of a value under another type refers to the same object. |
| `heap_reads::tag`, `heap_reads::nullish`, `heap_reads::checked`, `heap_reads::local`, `heap_reads::names_view_element`, `heap_reads::prototype` | Lookups change nothing on the heap. A tag tells absent values from live ones, and a prototype has a strictly lower rank than its object. |
| `f64::from_bits`, `integer_literal` | A float literal denotes the integer that conversion reports. |
| `Log`, `Log::default`, `Log::insert`, `Log::len`, `Log::read` | An insertion-ordered set. Its length fits in 64 bits. |
| `BitSet`, `BitSet::default`, `BitSet::contains`, `BitSet::insert`, `BitSet::remove`, `HSet`, `HSet::default`, `HSet::insert`, `HSet::remove` | Sets of indices or keys. |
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
| [Key overlap](property.rs) | R2 | Overlap accounts for shared text or symbol names and compatible index positions. Distinct concrete indices stay disjoint. Selector matching respects descriptor parts. A stored selector that can match a different key is reported as such. | The [name adapter](adapters.rs) supplies interned spellings and numeric names. |
| [Computed keys](property.rs) | R2 | The recorded key covers every text and every symbol that a value of the key type can name. A number names only numerals, a literal type only its text. A key that a caller passes on covers every name that its argument can have. | An object can convert to any name. The adapter supplies the arguments of the call. |
| [Reshaped objects](property.rs) | R2 | An object gets another storage if a write can leave it with something that its storage cannot hold. The storage of a tuple holds plain values at its items, that of a dictionary plain values under text keys. A plain write asks for another storage only then, a deletion only if it can name an item. Dynamic code reaches an object through a view, which cannot write the items of a tuple, so every such write asks for a list. A write finds every object that its receiver is or carries as a thrown value. If the type of the receiver leaves one unnamed, the write changes the objects that the origin of the receiver lists, and others only if the origin is open. | The solver supplies the key, the origin and the objects that dynamic code reaches. Each caller applies the write of a callee to the objects that it passed. |
| [Reported writes](property.rs) | R2 | A write reports every member that it can change on its target, or on any object if it has no target. A tested member keeps its narrowed type only if no reported write can change it. | The solver finds the target and collects the reports between the test and the read. An attribute change reports the value that it installs as a write. |
| [Direct reads](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | A direct read requires an exact data slot. A conflicting member, overlapping deletion or reconfiguration, prototype change, integrity constraint or reentry blocks it. | The slot index supplies every relevant candidate. |
| [Key projection](../crates/perry-frontend/src/engine/solve/property.rs) | R3 | Projection maps an unresolved argument to `Any`, which covers every name. Concrete keys retain their identity. | Installation and descriptor transfer share this [law](property.rs). |
| [Indirect writes](property.rs) | R3 | Every non-native write to an object records its key, whichever body created the object. A prototype write covers every key. On a possible built-in it also answers prototype questions, which a write to an unknown key does not. A fresh entry announces its row. | The solver supplies the writer, the origins and whether the receiver may be a built-in. The invocation adapter classifies calls. |
| [Installation lookup](property.rs) | R3 | A concrete lookup tests for an overlap in the shared or named row. A prototype question tests the shared row for replaced prototypes. A miss subscribes to the rows it tested. Other queries without a named bucket return true. | The change index starts valid and reader lists start sorted and unique. |
| [Unreported changes](property.rs) | R3 | A body can run without a call edge if it is boxed, a constructor or a host entry. Such a body consults the index about every object that it did not create. Any body consults the index about exposed objects. | The solver supplies the visibility of an object and whether its name is symbolic. |
| [Lasting denials](property.rs) | R3 | A reader with unreported changes that was denied a property or prototype question runs again, at the latest once any guest write answers it. This holds after any history of lookups, publications, runs and retirements. | The solver changes the index and its subscriptions only through these operations. |
| [Method probes](property.rs) | R3 | A match that preserves its origin takes priority over opaque matches. For a residual presence or prototype query without a match, the change index determines the answer. | A match loses its origin when its key names every text or every symbol. The solver supplies candidate rows, traverses prototypes and applies the answer. |
| [Built-in members](property.rs) | R2 | Before a built-in member is used without a lookup, a question is denied that any guest write able to hide the member would answer. A write to records and class instances cannot hide the member of another object. Without a name, only a replaced prototype hides it. Before a protocol calls a built-in member, such a question is denied for every type that admits an object or a function. *Lasting denials* then covers later writes. | The solver supplies the kind of the receiver, the types that a written object can have, whether guest code can reach objects of that kind and the members that a protocol reads. `await` looks up `then` under its own rule. Iteration over a built-in iterator asks about `Symbol.iterator` but not about `next`. The runtime rejects such writes to a promise. Reads in the Node.js modules that the compiler provides, class instances and ordinary objects that adopt a built-in prototype are outside. |
| [Runtime lookup](holder.rs) | R2 | A readable lookup selects the nearest own entry along the permitted chain. An inherited lookup that misses a numeric key on a typed array stops there and identifies that array. | [Heap reads](adapters.rs) supply ownership and a parent of strictly lower rank. Interpreting an explicit null prototype is part of the adapter. |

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
| [Dependency routing](requirements.rs) | R2 | Operation revisits depend on the port, visible change, specialization and first-pass position. A change in the parameter-visible shape schedules the input argument. | [The verifier](verify.rs) models `ValueState` as two opaque facts and a demand. MIR constructs the dependencies and the before and after states. |

## Time complexity

For each source i, Qᵢ counts distinct exports and Dᵢ counts distinct consumers. Each export goes to each consumer, giving P = Σᵢ (Qᵢ × Dᵢ) deliveries. Across completed calls, ΔP counts newly enabled deliveries. A counts external calls to `publish` and S counts calls to `subscribe`, including repeated inputs.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Descriptor reads](transfer.rs) | R3 | Export and consumer logs together incur ΔP indexed reads. | The [log adapter](adapters.rs) counts each read. Local-key logs incur none. |
| [Descriptor offers](transfer.rs) | R3 | Local-key logs receive A + ΔP insertion attempts, including duplicates. Each distinct local key causes one export attempt. Consumer logs receive S attempts. | Reader fan-out and collection costs are separate. |
| [Cache clears](subscriptions.rs) | R3 | An announcement clears the cache only when the active reader projected the announced row in the current evaluation. Finishing an evaluation changes its number. | Rebuilding cached entries is a separate cost. |
| [Operation revisits](requirements.rs) | R2 | An eligible operation enters the queue only if it precedes the first-pass cursor and is absent from the queue. | One dependency per call. The solver determines how often it presents that dependency. |

The counted accesses total O(A + S + ΔP). From empty rows, a constant bound on exports per source reduces this to O(A + S). Context creation, imports and reactivation incur separate costs.

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Descriptor rows](transfer.rs) | R2 | Each row stores distinct local keys, Qᵢ distinct exports and Dᵢ distinct consumers. | The count covers log entries. Allocated capacity and peak scratch space remain open. |
| [Subscriptions](subscriptions.rs) | R2 | Each fact stores at most one entry per reader. Retirement leaves entries of live readers only. | Insertion preserves an initially ordered, duplicate-free list. |
| [Reader queue](scheduling.rs) | R2 | Canceled entries never outnumber live readers after insert, cancel or drain. | The bound counts deque entries in a valid queue. Bitmap storage and retained capacity are separate. |
| [MIR queue](requirements.rs) | R2 | Each pending job and each waiting call occurs once. A pop removes the first job and releases its membership. Calls that wait for an argument come after every pending job, and the queue runs dry only when none is left. | The initial membership set agrees with the queue. A call that waited gets a context. |
| [Weak tables](ephemeron.rs) | R2 | A full table gets room for twice its live entries, in at most eight buckets or four per live entry. | The collector clears the keys of dead entries. A table without insertions keeps its buckets. |

## Mutations

A mutation puts one defect into the function that owns a decision. The last column names the guarantee above that must reject it, or the integration test for a decision outside the proofs. *Work only* and *space only* defects verify under `--cfg ignore_work` and `--cfg ignore_space`.

| Owner | Defect | Must fail |
| --- | --- | --- |
| `Routing::new` | Lose or repeat an incoming edge or ignore an async user | Shared bodies |
| `Boundary::private` | Admit WIT or asynchronous bodies | Shared bodies |
| `Routing::visit` | Ignore a signature or region mismatch, accept a retired target or return the source | Shared bodies |
| `Routing::redirect` | Accept a stale slot, clone the source symbol or omit the write | Shared bodies |
| `Routing::check` and `consistent` | Accept a wrong caller or target, changed call kind, skipped check or truncated readback | Shared bodies |
| `Checked::erase` | Retire the selected representative | Shared bodies |
| `WordOperands::new` | Classify both operands from the left interval | Word operands |
| `WordOperands::at` | Read the first proof for the second operand | Word operands |
| `WordProof::classify` | Select a narrow cast when bounds are missing | Word conversions |
| `WordProof::classify` | Ignore the lower word limit | Word conversions |
| `WordProof::classify` | Ignore the upper word limit | Word conversions |
| `WordProof::classify` | Ignore the upper wide limit | Word conversions |
| `Selector::answers_other_keys` | Answer no for a recorded reentry | Key overlap |
| `Selector::needs` | Let a write to any name resize every tuple | Reshaped objects |
| `Selector::dynamic_needs` | Keep a tuple whose existing item is written | Reshaped objects |
| `Provenance::is_open` | Take every origin for open, or none | Reshaped objects |
| `TypeTable::receivers` | Name only the thrown value and not the object that it carries | Reshaped objects |
| `TypeTable::can_be_thrown_as_is` | Leave out tuples | Observed throws |
| `ValueKind::converts_natively` | Convert a value union or a caught value natively | Primitive conversion |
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
| `Probe::guarding` | Ask nothing about objects that guest code can reach | Built-in members |
| `Probe::protocol` | Ask nothing about a map, a set or an iterator | Built-in members |
| `Facts::reaches` | Test the reachable prototypes without subscribing | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::mutate` | Leave the prototypes of a written object unmarked | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::mutate` | Let a write to parsed text reach every tuple | `origins::tests::a_write_to_parsed_text_leaves_every_tuple_in_its_slots` |
| `Solver::presence` | Count the built-in method itself as one that hides it | `lower::tests::nullable_property_guards_follow_control_flow` |
| `Solver::hides_builtin` | Ask in modules that the compiler provides | `node.buffer.conversions` |
| `std_json_instanceof` | Compare the class of the value and ignore its prototype | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::eval_method_call` | Call the method of a class although the program assigns a property of that name to an instance | `cases/prototypes.ts` |
| `Solver::construct_class` | Keep the type arguments of a class that dynamic code reaches | `cases/prototypes.ts` |
| `invoke_replaceable` | Call the built-in without comparing it with the member that the receiver holds | `cases/prototypes.ts` |
| `Solver::may_resolve_natively` | Judge an array by its class only | `object_test::exports_observe_changes_that_other_exports_made` |
| `Solver::request_instance` | Keep the arguments of a found instance apart from those of its parameters | `cases/text.ts` |
| `Solver::request_instance` | Specialize for each empty list | `diagnostics_test::inference::generic_specialization_budget_is_per_function` |
| `Ty::absence` | Name no absence | Absent members |
| `sift` | Keep every member | Absent members |
| `placed` | Let a slot without a present value check a dynamic value | Slots |
| `Solver::fixes_slot` | Let `never` or `null` fix the layout of a slot | `cases/narrowing.ts` |
| `Absence::beyond` | Admit `undefined` for every element of a tuple | Absent elements |
| `Absence::beyond` | Admit no absence for a source without a fixed length | Absent elements |
| `Body::is_detached` | Count only host entries as bodies without a call edge | Unreported changes |
| `Value::computed_key` | Record a key that can be a symbol as text | Computed keys |
| `Value::computed_key` | Take every key of a dictionary for text | Computed keys |
| `Selector::write` | Report no change for a deletion | Reported writes |
| `Write::overlaps` | Ignore a write without a known target | Reported writes |
| `supplied` | Take an argument after an array spread for the one at its position | Computed keys |
| `Selector::import_key` | Keep the callee's key in a listed member | Computed keys |
| `Value::computed_key` | Take a key that is not a number for one | Computed keys |
| `Property::unresolved` | Return argument keys unchanged | Key projection |
| `Property::unresolved` | Map argument keys to the first index | Key projection |
| `Selector::erases_origin` | Treat `Any` as an identified key | Method probes |
| `Changes::record` | Add an entry without announcing its row | Lasting denials |
| `exclusive_data` | Ignore an overlapping deletion | Direct reads |
| `lookup_holder` | Skip a typed array that claims the key or report the receiver in its place | Runtime lookup |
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
| `TypeTable::regroup` | Keep a union whose members became one | `engine::tests::a_union_follows_the_layouts_of_its_objects` |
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
