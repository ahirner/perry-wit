# Perry-WIT Architecture

Perry-WIT compiles static TypeScript into WASI 0.3 components through Perry HIR, typed SSA MIR built on [pliron](https://github.com/pliron-org/pliron), and core WebAssembly.

## Pipeline

The resolved WIT world feeds seven of the eight compiler stages:

```text
                 ┌────────┬──────────┬────────────┬─ resolved WIT world ─┬─────────┬─────────┐
                 ▼        ▼          ▼            ▼                      ▼         ▼         ▼
TypeScript ─► Source ─► Infer ─► Elaborate ─► Contract ─► Optimize ─► Codegen ─► Link ─► Component ─► .wasm
                 1        2          3            4           5          6         7         8
```

| Stage | Representation | Role |
| :--- | :--- | :--- |
| 1. Source analysis | TypeScript AST and Perry HIR | Loads source files, resolves generated declaration imports, binds WIT exports and resource classes, desugars `using` and `for await`, and lowers to Perry HIR. |
| 2. Inference | Perry HIR and solved instances | Binds source imports to WIT names indexed in `WorldTypes`, interns types in `TypeTable`, and records dispatch targets and resource operations per HIR expression while borrowing bodies, defaults, and class fields from source declarations. |
| 3. Elaboration | Typed SSA MIR | Projects reachable specializations upfront (eager MIR) from solved per-site decisions, preserving JavaScript evaluation order and lowering closures, promises, timers, resources, and `try`/`catch`/`finally`. |
| 4. Contract binding | pliron MIR and WIT | Checks export arity, sync/async agreement, and 64-bit `bigint` boundaries and constrains export numeric domains. After optimization, rebinds specialized exports and validates command-only top-level code. |
| 5. Optimization | SSA MIR | Runs preparation and specialization, fixed-point simplification and SROA, bounds elision, and ownership and lifetime lowering. Shared promise-state facts expose already-fulfilled payloads at future transfers. |
| 6. Code generation | Core Wasm (`pliron-wasm`) | Validates structural export compatibility, splits `async` functions into stackless state machines, inserts GC safe points and Canonical ABI adapters, structures control flow [[1]](#ref-1), schedules operand-stack trees, and allocates locals. |
| 7. Linking | Linked core Wasm | Traces reachability from emitted helper imports and conditional `cabi_realloc` needs, relocates `#![no_std]` runtime and standard-library functions into direct local calls, and validates the stackless Wasm profile. |
| 8. Component encoding | WASI 0.3 component | Embeds WIT metadata, encodes Canonical ABI [[2]](#ref-2) wiring via `wit-component` (with a temporary unit-future anchor for promise signals), validates the stackless component profile, and strips custom sections by default. |

Top-level statements collect into one function: an async `wasi:cli/run` body in a command-only module, or a one-time module initializer when exports or resources are present. Without top-level `await`, the initializer runs synchronously on first entry to any export or command. With top-level `await`, commands and async exports await it once and synchronous exports are rejected. Module-level bindings persist across calls in static linear memory.

For `perry:http-handler`, the frontend lowers the source and its injected `handle` adapter against the caller's SDK world. The embedded `wasi:http/handler@0.3.0` world supplies the component's export ABI. The export task stays alive until the host finishes reading the streamed response body.

## Workspace

The compiler workspace separates these responsibilities:

| Crate | Responsibility |
| :--- | :--- |
| `perry-contract` | Traverses resolved WIT contracts and defines TypeScript and export naming conventions. |
| `perry-input` | Loads modules, normalizes Perry HIR, binds WIT exports and resource classes, and generates TypeScript declarations. |
| `perry-frontend` | Computes a fixed point over the bound inputs, selects specializations, and lowers the resulting plan to SSA MIR. |
| `perry-mir` | Defines typed executable MIR, `ProgramFacts`, and the four-phase optimization pipeline. |
| `perry-codegen` | Lowers MIR to `pliron-wasm`, inserts async splits, GC safe points, and Canonical ABI adapters, and reports allocation tiers. |
| `perry-wit-diagnostics` | Holds source spans, error categories, and portable diagnostics. |
| `pliron-control` | Provides the operation schema and control-flow operation macros, SSA liveness analysis, and Tarjan SCC graph utilities shared across dialects, codegen, and the linker. |
| `pliron-wasm` | Implements the Wasm SSA dialect and core-Wasm backend: CFG reducibility, Ramsey structuring, operand-stack folding, local coloring, peepholes, and binary encoding. |
| `perry-rt-build` | Reads runtime package metadata to build embedded Wasm runtime modules and compile WAT JSON codecs. |
| `perry-wit` | Orchestrates WIT loading, contract binding, HTTP handler adaptation, runtime linking, component encoding, and the CLI and SDK surfaces. |
| `perry-conformance` | Runs differential capability and contract suites comparing Wasmtime execution against Node.js. |

In Stages 1–3, `perry-input` provides the source and export witnesses. `perry-frontend` returns an eager SSA MIR module with bound export targets. Stages 4–8 handle contract checks, MIR optimization, WebAssembly lowering, Canonical ABI marshalling, linking, and component encoding.

A standalone validator compares prepared HIR with SSA after slot promotion. It reports a local verdict per declaration and checks the module's exports and specialized calls together. For a linked module, Verus proves agreement on results and operation histories for each export and every invocation in its finite call tree, given converted host arguments and the contracts of primitive operations. Synchronous calls can return or throw. A throw preserves the callee’s effects and propagates the payload to the caller or its recognized catch block. [The proof boundary](proofs/README.md#translation-validation) describes unsupported programs and the extraction assumptions.

## Module resolution

The source stage classifies `.js` files as Node does. Outside a package of ES modules, a file without module syntax or top-level `await` is a sloppy script. Later stages handle strict code only, so the source stage rewrites block functions and `eval("text")` statements of such a script (ECMAScript Annex B.3).

The loader flattens the module graph before HIR lowering. Type-only imports and re-exports carry declarations without evaluating their modules or shadowing runtime values such as the built-in `Error`.

A WIT resolver and declaration ID identify one type across SDK paths, re-exports, and imported function results. A supplied SDK may describe a wider world. Its extra declarations remain ordinary TypeScript types. The SDK generator and resolver expose `*Input` aliases for types that transitively contain `list<u8>`.

## Type inference

The source index owns expression IDs and declarations. The solver specializes each body against this shared index. Once inference finishes, the planner takes the index, the function ID allocator and the live call decisions. Lowering uses the finished plan to attach the source function and specialization IDs to MIR functions and their calls. Global bindings carry their source local ID. Symbols still resolve callees in Pliron.

The solver prioritizes new specializations over readers awaiting another evaluation. Each body or callback subscribes to the facts it reads, including absent slots. A new reference, write, exposure or earlier delivery wakes its readers even when result types stay the same. The solver checks reachability after creating instances and before convergence. It removes subscriptions for retired instances and schedules their bodies and callbacks if they become reachable again.

After the worklist drains, empty elements settle to `never`, and an observed reference with a type but no remaining evidence becomes open. The solver then chooses storage formats, which can wake readers again. A build with debug assertions evaluates every body once more and checks that no fact changes.

### Bindings

The frontend records each declaration’s initializer, assignments and captures in `LocalInfo`. It consults the source where HIR represents a missing initializer and an explicit `undefined` alike. A generator frame slot reserves space without contributing a value to inference.

Lowering chooses a local, a module slot or a shared cell. A [binding](docs/src/semantics.md#bindings) that code can access before initialization carries a readiness bit and its source name. If no path reaches the declaration, its payload type settles to `never`. The source step gives each iteration of a `for` loop its own copy of the head variables that a function captures. If only the update writes them, the copy never changes, so the function holds its value instead of a cell.

Storage belongs to the location of a variable. A body finds the location through the activations that enclose it, so the functions that a generator is split into read the variables of the generator like any other function inside it.

### Objects

A type names an object, and the object has the layout. The type of a function, class instance, array, tuple, record, dictionary, collection, iterator or promise is its location. A location holds one layout, whose slots hold types again and can name any object, including the one that owns the slot. An interface or an alias of a record names one location for each list of its type arguments, and its slots are resolved after the name. Any other written type describes a value without naming an object. A slot that receives a described value creates the object. Descriptions with equal slots are one type, also after the objects in those slots became one. An array has the location of the expression that creates it.

A write joins the value into the slot of the object, so every view reads the widened slot. Objects that meet in one slot become one. Their slots and their declared types join, and every type that named one of them names the object that remains. Records become one if their fields match and no literal field tells them apart, which keeps the arms of a tagged union separate. A tuple that meets an array becomes a list. An iterator and its collection hold the same slots. A slot names every object that it receives. It becomes dynamic only if a dynamic value or more than 256 objects reach it. Dynamic code writes into the same native storage and throws a `TypeError` for a value that the slot cannot hold.

The specialization key of a call describes the structure of its arguments. A call that finds an existing specialization makes its arguments one with the objects that the parameters name. The argument of a recursive call that contains the argument of an outer call becomes one object with it, which then contains itself.

The solver chooses machine layouts once the types settle. Records that meet in one slot share one physical record with a slot for each field of any of them. Records with equal fields share one machine type, while each class and each recursive record has its own. A list, tuple, collection or promise that contains itself without a record between them boxes the slot that closes the cycle. A slot that becomes dynamic boxes the values that it held.

An edit is a change under a key. Each object has one list of the edits that the program can make: a stored value, a deletion, a definition with attributes, an accessor, another prototype, an integrity level, or a member that the declared type leaves out. Every question about a property names the edits that can answer it, and the reader subscribes to them. The same edits decide whether a field keeps its typed slot, whether a guard survives, whether a method is still the built-in one, whether a read can run code and whether an array has holes. An edit under a computed key answers for every property that the key can name.

Code that holds an object without knowing its type publishes its edits. They concern every object that such code can reach. An object becomes reachable when it is stored in a dynamic value or passed to an unknown function, and so do the objects in its slots, including later ones.

The edits of an object also determine its storage. A tuple keeps fixed slots only when its width and presence are known. Typed JSON decoding checks fixed widths at runtime. Optional or rest elements and edits that can leave holes require an array, so deleting the last element leaves its length intact. A list whose items receive accessors or attributes is a dynamic array, and a dictionary with a symbol key is a dynamic object.

Callers inherit the edits of their callees. The summary of a function lists its edits in terms of its parameters, its receiver, its new objects and objects of unknown origin. Each call substitutes the arguments and adds the result to the summary of the caller. Writes in later jobs, such as those after an `await` or in a queued callback, have their own list. A function with more than 64 distinct writes counts as one that can run any code, as does an unknown callee. Recursion ends because a summary only grows.

Objects of a built-in class such as `Date` or `Uint8Array` share one type. The members of a class that extends it are edits of that type.

An annotation can describe a view of an existing record. Arguments and results keep the original object, including any extra fields. If a conditional selects between two records, both keep their fields and the result names both. A fresh literal takes the layout of its destination at construction. Storing or casting an existing object never copies it. Spread, `JSON.parse` with an expected type and export adapters create new objects and convert each item.

### Property access

A property read can select a data slot or call a getter. The solver tracks both possibilities and keeps the lookup base separate from the receiver. In `super.x` the getter comes from the prototype and runs with the original `this`. Its result carries the references returned by that call. A setter receives the original argument. Lowering uses the selected access at the source site.

Checking presence, inspecting a descriptor and deleting a key do not read the property value. Copying takes a snapshot of own keys, checks each key’s current enumerability and then reads it. A getter can delete a later key. `Object.assign` writes through a target setter. Object spread creates an own data property.

### Narrowing

The solver invalidates guards on a binding when an assignment replaces it. An edit invalidates the guards on every path that it can change through any alias. An assignment of a present value then narrows the path that it wrote, unless a getter or setter lies on that path. A read that can run an accessor has the writes of an unknown call.

A call invalidates guards with the writes that its callee makes before it returns. Its writes in later jobs constrain storage immediately and affect guards after the next suspension. A guard must hold on every incoming path. A write after a conditional `await` can still be synchronous along a path that skipped the suspension.

At an opaque call or suspension, the solver checks which bindings other code can reassign and which properties it can reach and write. A saved scalar retains its own type. Lowering uses the surviving guards to select a tagged payload or unwrap a present value before adapting it to the caller’s expected layout.

A slot whose annotation names a primitive or a built-in class checks each value of unknown type that it receives and throws a `TypeError` for any other.

### Structural inference

The solver resolves each name in a written type once for each list of type arguments. An alias stands for its target, a class for its instance, and an alias that names itself makes a location of each list or record in its target. A location whose declaration describes no slots takes those of its values. A declaration that keeps applying itself to new arguments becomes dynamic. A class with subclasses fixes no layout, so a binding of that type takes the layout of its values. `Extract` keeps an object if any of its values match, and `Exclude` drops it if all of them do, since one object can stand for several declared records. An intersection recovers the underlying scalar for branded primitives and combines [record fields](docs/src/semantics.md#objects) by name. A shared record layout must preserve the slots visible through each alias. A WIT result can project away extra fields and supply omitted optional fields.

`ChildPairs` matches fields by name, tuple slots and parameters by position, arrays by element and promises by fulfillment. Rebuilding the left type preserves its unmatched positions. A record index or callable result has its own slot. Record joins preserve field flags and JavaScript enumeration order.

Assignments, joins and calls connect the objects that both sides name in the same place. Tuple annotations and `as const` supply positional context. Checking an annotation creates no write.

Inference matches the written parameter types against the arguments of a call. A free type parameter binds the argument itself. Two applications of one declaration pair their arguments, and any other declaration matches in a scope that binds its own parameters. Each instance keeps its type arguments by name, and a written type resolves under them, so no solver type contains a type parameter. Record fields and array method parameters give fresh literals context before conversion. A concrete element type constrains the layout of an empty literal. A callable signature leaves the layout to the functions stored there.

### Classes

Each ordinary class evaluation owns one constructor and prototype. Direct construction, `super`, dynamic construction, and WIT resource signatures constrain the same open parameter slots, including the element cell of an open rest parameter. Only class type arguments specialize a generic class. All instances of one specialization are one object of the solver, whose slots are the fields and whose declared type holds their annotations. A class that dynamic code reaches has one instance for all of them. A call of a method uses the class directly unless the program assigns a property of that name to an instance.

The HIR boundary separates constructor captures from source parameters and arguments so they never contribute to `length`, `arguments.length` or rest values.

### Export adaptation

Each WIT export binds to a witness specialization. The solver describes the values that cross the boundary, and the host calls the implementation directly if its signature has those types. Otherwise an adapter converts each part by its representation. The host always sees the declared layout: exports and imports copy a record that the program widened, field by field, and a value that its declared field cannot hold throws a `TypeError`. Internal calls retain the solved guest type. A field that the host type asks for and that only an edit gave to the object is read from the object. The accessors of a value run once, before the adapter reads it.

### Exceptions

Each specialization tracks thrown values in a storage cell. Synchronous calls propagate them to the enclosing handler. Async calls carry them on the promise until an `await` or rejection handler consumes them. At a `catch`, lowering converts each payload using its original type. Dynamic inspection preserves identity through boxing.

### Functions

A function identity names its template and capture owner. Each identity and each class has one object, whose layout never changes and names the code that a call runs. A slot lists the function objects that it can hold, and a declared function type only describes them. The values decide which functions a slot of that type holds, and whether it needs storage: an expression that can only be one function without captures has none. Static calls specialize directly. A finite set of callees stores one environment per identity. Strict equality compares both identity and environment, so closures used in comparisons get a distinct environment for each evaluation.

Reading or writing a function as an object, or storing it in a dynamic value, gives it a callable JSON node. A dispatch arm selects code. The receiver and captured environment come from the actual object. Two closures that share code can still have different captured cells. Each live arm contributes one row with its length and optional name.

`SourceCall` describes calls, forwarded calls and construction for inference, effect substitution and lowering. All three expand literal spreads in the same order. A bound function retains the target, original receiver and argument prefix. Construction supplies its own receiver. The callee initializes parameters from the supplied arguments and allocates an `arguments` object only when observing the count alone is insufficient.

A built-in’s home identifies the namespace, constructor or prototype that owns it. The ABI registry supplies its global visibility, prototype chain, display tag and native descriptor. Direct calls and calls through a saved function use the same member identity. Borrowed calls keep the supplied receiver.

## MIR construction

Lowering resolves the plan’s types and declares the calling conventions before building function bodies. Each body borrows the same definitions and opens a scope over the module’s bindings. Async imports and promise conversions reserve a wrapper name before emitting its body, so nested conversions reuse that name.

The MIR cursor owns the current block, the exception destination and the insertion point. It places local slots in the entry block and checks writes to objects that can be frozen. Expression lowering evaluates a property reference once and uses the same key for the read and the write.

### Composite layouts

Dictionaries lower to arrays of key-value entry records, or to a dynamic object if their values are dynamic. The entries allow MIR heap analysis to track dictionary values uniformly with array elements. Dynamic code reads, writes and deletes the same entries. Open heap summaries mark parsed JSON, spreads, external inputs, and overflowed alias sets so the optimizer preserves retained JSON fields whenever downstream operations can observe them.

- **Scalar unions** use one 64-bit word. A number is its own bits. Other members put a signaling-NaN head for their class above a 32-bit boolean or reference. The collector traces the low half of every such word, so a number whose low half falls inside a live allocation retains that object.
- **Discriminated object unions** can share a native record. The omitted-property sentinel marks fields absent from an arm.
- **WIT variants** use their declared case and payload layout.
- **Arrays, promises, and built-ins** can reuse a native layout when all arms share it.
- **Mixed unions** of objects without a common native representation use boxed values. A box refers to the native object, so a read that expects the layout of one member takes the object out of the box and throws a `TypeError` for another member.
- **Tagged records** with a payload become a variant only if no code changes a member in place or takes it out of a box.

## Optimization

An intrinsic can have a failure channel even when its operands rule out an exception. Inlining and dead code elimination both use `may_throw` to check each operation. `Edits::edit` invalidates the inline summary of each changed function and queues it for cleanup.

`ProgramFacts` records interprocedural numeric refinements (integer domains and intervals), purity and allocation effects, parameter escape provenance, receiver presence, promise outcomes, and heap summaries across recursive call cycles. The numeric analysis propagates ranges forward and the bits that uses read backward [[3]](#ref-3). A `number` uses an integer register while its range stays within ±2<sup>53</sup>. A `bigint` uses one while the register holds every result or every bit that a mask leaves. A stronger demand on a result without a declared integer width schedules a pass over its return sites. Requests that arrive before the pass starts share it.
Refinements select native `i32`, `i64` or `f64` representations and specialize synchronous and asynchronous callees for known integer arguments. Numeric ranges and heap facts eliminate redundant access checks.

The range of an index also classifies an array access. An index that dense storage holds needs no check, and any other array index throws `RangeError`. The solver creates an array as a dynamic one, whose length is independent of its stored elements, when the source spells a length or an index beyond dense storage. A number that is no array index names a property in the property object of the array, whose element layout stays the same. A read compares its index with the dense indices only if the program writes such a property and the array can be its target.

Object references travel forward along value flow through MIR heap cells and the fulfillment slots of promises. Records and arrays keep the field and element types that the solver chose.

A function without captures has a `StaticFunctionType` indexed by source function, and a `StaticFunctionOp` materializes the value. Arguments and results keep their source order. A record type lists properties and captured variables of such a type after its stored fields, so its storage stays the same when preparation erases them. Calls, returns, allocations and reads state these values through the validation boundary.

MIR preparation promotes slots, erases static functions from SSA, signatures and allocations, expands source operators such as `!` and `+`, specializes callees, inlines small leaves and promotes read-only record parameters. Receiver checks and specialization use the same facts. Receiver proofs follow the original operations into the rewritten bodies. The optimizer requests `Specializations` with entry points for rewriting. Later passes and codegen request `Summaries`, which computes only generic facts.

Inlining and effect analysis visit call graph components in callee order. Functions in a recursive component share transitive effects. A handler in the caller can stop a synchronous exception. The caller checks for collection before it calls an atomic constructor.

Cleanup runs a local pliron worklist per function, including SCCP, block argument simplification, closed-record SROA and dead-code elimination. An ordered set holds the functions that need a pass. A local change or an inlined call returns the affected function to this set. The inliner examines the whole module each round. Debug and test builds check that each changing round decreases the IR complexity measure.

Promise projection, JSON round-trip normalization, unwrap reuse and bounds elision reopen the functions they edit for a second cleanup fixed point. Finally, ownership lowering reuses uniquely owned appends in place, lowers single characters to Unicode scalars, splits oversized functions into parts the Wasm engine compiles separately (dominator subtrees and groups of branch-table arms with one entry and returning or scalar-selected exits), and assigns synchronous frame lifetimes.

A JSON decode has an input, a schema and a result type. Its schema defaults to the result type. When storage changes, a position still uses the declared decoder. A tuple schema gives the required count and the position of the rest element, if any. An array stores only the supplied elements. A rest followed by required elements uses the graph reader because the suffix starts at an offset from the end. Both readers box the decoded value for a dynamic slot. When a member declares a 64-bit integer, the graph reader also keeps the exact sign and magnitude alongside the double. This lets two members read the same token as a number or a bigint without parsing it twice. A choice prefers a match that needs no conversion. If every match converts integers, the reader compares their sorted conversion paths. Nested choices cache the result and its paths relative to the child.

A native descriptor selects a physical representation and a JSON conversion independently. For example, an absence-only field and a number share the same 64-bit carrier. Only the number accepts a numeric token. The ABI defines both decisions, slot access and absence encoding. The WAT decoder traverses fields and elements using dispatch generated from that table.

`JSON.stringify` normally serializes a boxed value. MIR can replace a single-use stringify/parse pair with a native copy when the schemas preserve observable fields and intervening effects preserve the snapshot. The copy converts an undefined array element to `null` and omits an undefined object property.

## Code generation

In `perry-codegen`, `abi` describes canonical layouts. `boundary` reads and writes those layouts with the same instruction cursor that `function` uses to lower MIR. The cursor owns the insertion point. Each body tracks its own values, exits and roots, and borrows one module image for imports and static data.

The MIR catalog gives each runtime helper a typed handle. A call that needs a value accepts only a handle with a result carrier. Dynamic intrinsic dispatch reads the same catalog to decide whether to bind a result.

Optional values reserve sentinel encodings inside the value's own representation: signaling-NaN payloads `0x7ff0000000000001` to `0x7ff0000000000003` for `undefined`, `null`, and omitted properties in `f64` and value unions, addresses `0` to `2` for heap references, and `2` to `4` for booleans. WebAssembly arithmetic produces quiet NaNs exclusively, keeping every computed number disjoint from these sentinels. Programs with such values also quiet each `f64` that the host supplies to an export or returns from an import, and binary views quiet each number that they read.

Throwing functions return a WebAssembly multi-value exception status. `try`/`catch`/`finally` blocks branch on non-zero status to shared unwinding blocks while letting `process.exit` bypass user handlers.

In `pliron-wasm`, irreducible CFGs receive guard dispatch before Ramsey's dominator-tree structuring [[1]](#ref-1). Constants rematerialize at use sites, single-use expressions in the same basic block stay on the WebAssembly operand stack when effect and trap ordering permits, and remaining values share WebAssembly locals across non-overlapping live ranges via interference-graph coloring with branch-argument coalescing.

The compiler and linker query `wit-parser` with the same selected world. Layout caches belong to that world. A borrow of a resource defined by an exported interface flattens to a pointer, even through an alias. Imported borrows and owned handles flatten to `i32`. The distinction matters before wasm32 lowering.

Code generation emits core export wrappers for `<export>` (plus `cabi_post_<export>` for task-scoped synchronous exports) and, for each async export, the callback ABI entry points `[async-lift]<export>` and `[callback][async-lift]<export>` backed by an internal completion function. The linker re-exports `cabi_realloc` from the runtime whenever the world's boundary requires host-initiated guest allocation.

## Memory

A component has one linear memory backed by the `talc` allocator. `perry-wit --explain-tiers` reports its module-wide heap strategy and per-function statistics.

- **Task regions** apply with memory checks off when emitted MIR contains no resource types and `ProgramFacts` proves bounded allocation without suspension or reentry. Each task-scoped export bump-allocates in chunks growing from 4 KiB to 64 KiB, gives allocations above 16 KiB a dedicated chunk, and frees its region in bulk on exit (`cabi_post_<export>` for synchronous exports, while pure scalar exports bypass task setup).
- **Fixed instance state** keeps a separate region for a bounded module initializer if later calls preserve all retained references. An export can overwrite bytes in a permanent buffer. Replacing a retained child through an alias requires collection.
- **Precise collection** otherwise. Small objects allocate from non-moving, size-classed pages with mark bitmaps, swept after each marking, while larger objects receive dedicated pages that are marked during tracing and freed immediately upon collection when dead. Each record type carries a static pointer-offset descriptor so tracing skips opaque byte buffers and scalar payloads. Each activation keeps its references in a root frame on a chunked root stack whose frames never move: a reference is stored where it is defined, in a slot assigned over SSA interference, and slots of dead references are zeroed before the next safe point, so a collection mid-call sees exactly the live roots. The low half of a number in a [value union](#composite-layouts) is the only conservative reference. Safe points also clear dead references in suspended frames. Task-end collection requires an empty root stack, no live host pins, and no registered tasks. It then runs if forced or due, or if all global roots are null.

`WeakMap`, `WeakSet`, `WeakRef` and `FinalizationRegistry` share one entry layout. Marking traces the value of an entry once its key is reachable and repeats until it reaches no further key. It then clears the remaining entries, so a value that refers to its own key is collected with it. Collections and registrations share one hash table of weak rows. A full table moves its live rows to one with room for twice as many. `new WeakRef` and `deref()` keep the target alive until the task suspends or finishes. The linker includes this pass only for programs that allocate weak entries.

Non-escaping scalar records in synchronous functions that still require an address pack into one per-function activation frame (up to 448 bytes), reusing slots across loop iterations. Under precise collection the frame frees on return, while under task regions it reclaims with the task.
For streams, backward liveness analysis detects operations whose results die before the next operation of the same class in a function: `reader.read()` leases and reuses one promise, `{ done, value }` record, `Uint8Array` view, and 8 KiB chunk buffer in constant memory, whereas `writer.write()` leases one promise.

Strings store validated UTF-8 bytes with cached Unicode scalar counts (precomputed in static data for literals) so ASCII indexing reads bytes directly and non-ASCII indexing scans with a cursor.
Canonical ABI return areas are zero-initialized and rooted before the host populates them, and export adapters release canonical scratch storage only after `task.return` completes (or streamed HTTP responses finish) or all pending host operations acknowledge cancellation.

Static data starts at address `16` above the reference sentinels, relocated library data begins at `max(data_end, 1024)`, and the shared scratch stack sits above it. The allocator claims the remaining bytes of the initial 64 KiB page before growing memory, keeping small components within a single page.

## Async

Code generation splits an `async` function into an entry point and a resume step. Backward liveness identifies values that must survive each `await` in the frame. MIR can project a fulfillment directly when a WIT import accepts a ready future.

The compiler uses one settlement decision for awaits, returns, resolvers and combinators. A native promise carries separate fulfillment and rejection projections. The resolving functions created by `new Promise<T>` share a claim on the result. The first call takes the claim before a getter can reenter either function. A pending input holds the claim until it settles.

The runtime retains the outcome for later observers [[4]](#ref-4). Settlement moves waiting observers to the [task queue](docs/src/semantics.md#async). The task drains ready jobs after entry and between host events. A suspended task uses a WASI signal to wake when another task settles a promise it observes. Cancellation detaches its observers and closes the signal.

The TypeScript runtime collects results for `Promise.all` and `Promise.allSettled` by input index. Each callback pair shares a completion check for its index. Dense arrays can use native combinator steps for `all` and `race`. Timers suspend on WASI monotonic clocks.

A synchronous export pins its result or exception while jobs run. It then allocates the Canonical ABI return area and lowers the value. Code generation emits the queue drain for modules that can queue a job or register a target for cleanup.

An instance keeps the registrations of all its `FinalizationRegistry` objects in one table. A row pairs the registry and the held value with the target and the unregister token, which indexes the row. The collector clears the entries of dead keys and leaves the rows in place. A task that runs out of jobs walks the rows present at that moment once and runs the callbacks of dead targets. Once a reachable function registers a target, every export can run the cleanup job. The checks for host work and for WIT futures and streams therefore include it.

Generator calls initialize parameters before returning a frame. Each request supplies a value and a completion kind. The frame keeps pending returns and exceptions across `catch`, `finally` and delegation. Inference projects the input, step result and rejection on that frame. At a call site only the demand to resume flows back to the producer. Substitution binds the caller’s argument. Heap reads and captured bindings can change across a suspension.

A normal step creates a fresh `{value, done}` record. Synchronous `yield*` can forward the delegate’s record intact. An async generator queues requests on one frame. Both `for await` and async delegation await the iterator result. Only the synchronous fallback also awaits the value inside each step.

A stream read can outlive its public promise. Releasing a reader lock rejects pending reads and returns in-flight bytes to the stream. Cancellation retains native transfer owners and pinned buffers until host acknowledgement. A `for await` loop over a native byte stream can consume chunks in place. Other sources use `Symbol.asyncIterator` with a `Symbol.iterator` fallback. Both paths close the iterator on early exit.

## Runtime

A separate Cargo workspace houses the freestanding `#![no_std]` runtime and standard-library crates. Three core layers provide the foundation: `perry-abi` supplies binary layouts, pure algorithms, and the WebAssembly panic handler, `perry-rt-sys` supplies guest imports, checked memory views, and host stand-ins, and `perry-runtime` owns allocation, tasks, promises, and instance state. Freestanding standard-library modules implement text and Unicode handling, compiled DFA/NFA regex matching, JSON parsing and codecs, numeric formatting and parsing (`parseFloat` and `Number(string)`), `bigint` arithmetic, incremental text decoding, binary views, calendar and `Temporal` math, Web/HTTP/stream APIs, and filesystem I/O.

Artifact packages declare their builds in Cargo metadata. `perry-rt-build` compiles each declaration into a `wasm32-unknown-unknown` shared-library module and assembles the WAT JSON codecs. The compiler build script embeds the resulting modules and pinned WASI WIT packages so compilation stays self-contained, with `PERRY_PREBUILT_RUNTIME_DIR` overriding the embedded artifacts.

Runtime release builds optimize each artifact as one unit (`opt-level = 2`, fat LTO, single codegen unit, aborting panics, stripped symbols). The `compact` profile applies size optimization (`opt-level = "z"`) to the bounded runtime, and target-specific Cargo configuration enables position-independent code for WebAssembly dependencies.

During linking, a reachability pass from emitted `"__perry_helper"` imports omits unreachable library functions and element entries while preserving indirect-table offsets. It folds constant library relocation globals into `i32.const`, deduplicates type signatures, and relocates surviving functions into direct local calls sharing linear memory, the scratch stack, and the heap. Calls to a helper and to its specialized variant share one function. `bigint` arithmetic, text decoding and binary views are separate artifacts, so a program can link them without the dynamic value library.

Runtime crates with native test harnesses run host unit tests in the runtime workspace. All embedded modules are verified end-to-end through the linker, the Wasmtime integration suite, and `perry-conformance`.

## References

1. <a id="ref-1"></a>N. Ramsey. [*Beyond Relooper: Recursive Translation of Unstructured Control Flow to Structured Control Flow (Functional Pearl)*](https://doi.org/10.1145/3547621). Proceedings of the ACM on Programming Languages 6(ICFP), 2022.
2. <a id="ref-2"></a>WebAssembly Community Group. [*Canonical ABI Explainer*](https://github.com/WebAssembly/component-model/blob/main/design/mvp/CanonicalABI.md). WebAssembly/component-model, living design document.
3. <a id="ref-3"></a>M. Stephenson, J. Babb, S. Amarasinghe. [*Bitwidth Analysis with Application to Silicon Compilation*](https://doi.org/10.1145/349299.349317). ACM PLDI, 2000.
4. <a id="ref-4"></a>B. Liskov, L. Shrira. [*Promises: Linguistic Support for Efficient Asynchronous Procedure Calls in Distributed Systems*](https://doi.org/10.1145/53990.54016). ACM PLDI, pp. 260-267, 1988.
