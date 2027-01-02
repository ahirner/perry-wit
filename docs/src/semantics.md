# Semantics

Perry-WIT accepts a statically typed subset of TypeScript.
Names, object layouts and host capabilities are resolved at compile time, and a construct outside the subset is a compile error with a source location.
Check for `null`, supply a non-null fallback or use optional chaining before reading a property such as `.length` on a nullable value.
A `typeof`, equality or tag check can narrow a union. A check on an own data property such as `item.name` survives a write to `item.count`. A callback that can replace `item` or change `item.name` requires a fresh check, including when it runs during an `await`.
Functions specialize on argument types at their call sites, up to 256 specializations per function.

## Bindings

- Reading or assigning a `let` or `const` binding before initialization throws a catchable `ReferenceError`. A closure can capture the binding before its declaration and read it after initialization.
- A `var` binding starts as `undefined` on entry to its scope. A `let` declaration without an initializer supplies `undefined` when execution reaches it. The compiler infers storage from the values assigned to the binding.
- Reassigning an initialized `const` throws `TypeError`. The object it refers to can still change through any of its aliases.
- Closures over a `for (let …)` variable keep the binding for their iteration. Closures over a `var` loop variable share one binding.

## Objects

- Interfaces, type aliases and object literals compile to records with fixed field offsets. Types with the same fields share a layout, while classes and recursive types receive dedicated layouts.
- In an intersection of closed records, a field is required if any operand requires it. For a `Point` with coordinates `x` and `y`, both `Partial<Point> & Pick<Point, "x">` and the reverse order require `x`. An omitted `y` reads as `undefined`. Shared fields need compatible types.
- Records keep their declared fields. Dynamic objects support string and symbol keys, data and accessor descriptors, and mutable prototype chains. Reflective classes use the same chain for inherited properties and `instanceof`. `Record<string, V>` dictionaries accept new keys, and `delete` removes dictionary keys and optional properties. An object type with an index signature is a dictionary even if it also names members. A dictionary that gets a symbol key, an accessor, attributes, another prototype or an integrity level is a dynamic object from its creation.
- Programs run as under `node --frozen-intrinsics`. Adding, changing or deleting a property of a built-in prototype, constructor or function, or changing its prototype, throws `TypeError`. Every object except a promise can still shadow an inherited method with an own property, including a built-in object such as a `Map` or `WeakRef`. A function can have its own `call` or `apply`. Iteration over a built-in iterator or a generator always calls the built-in `next`.
- `Iterator` provides `from` and `concat`, but not `zip` or `zipKeyed`. The [Standard Library](stdlib.md) lists its methods. A helper such as `map` returns a generator, so `Object.prototype.toString` reports `[object Generator]` and the helper has a `throw` method.
- `__defineGetter__`, `__defineSetter__`, `__lookupGetter__` and `__lookupSetter__` need their name in the source. `object[key]` reads `undefined` when only the running program knows that `key` holds one of these names.
- An empty literal in `const object = {}` or `const object: any = {}` creates a dynamic object. Aliases see later writes, including symbol keys. Use `Record<string, V>` for a typed dictionary or a declared interface for a fixed set of fields.
- A JavaScript read of an unresolved name checks the global object when the expression runs. If the property is missing, the read throws a catchable `ReferenceError`. The expression `typeof missing` still returns `"undefined"`. TypeScript diagnoses the unresolved name at compile time. The same holds for a standard member without an implementation, such as `ArrayBuffer.prototype.resize`: JavaScript reads `undefined`, and TypeScript reports an error.
- `Function.prototype.bind` preserves the first bound receiver and appends later arguments. Construction ignores the bound receiver. Perry can compile supported literal function bodies ahead of time. It cannot compile a function body supplied as a string at runtime.
- A named property that a record or an imported WIT resource constructor lacks reads as `undefined`. `tsc` reports the properties that no type declares. Optional WIT input fields accept `undefined` as `none`.
- Classes exported inside a WIT interface object adapt directly to exported WIT resources, keeping each instance alive until the host drops its canonical handle and running `[Symbol.dispose]()` on drop when defined.
- `new WeakRef(target)` accepts objects, functions and symbols outside the `Symbol.for` registry. Construction and a successful `deref()` keep the target alive until the current task drains its microtasks and suspends or finishes. The collector chooses when to clear an unreachable target, and `deref()` then returns `undefined`. Assigning `ref.deref` shadows the inherited method on that instance.
- `new FinalizationRegistry(cleanup)` calls `cleanup(heldValue)` after the collector finds a registered target unreachable. Targets and unregister tokens are objects, functions or symbols outside the `Symbol.for` registry. A target must differ from its held value. The registry holds its callback and held values strongly, and targets and tokens weakly. `unregister(token)` cancels every matching registration whose callback has yet to run. A registry that becomes unreachable drops its registrations. The collector chooses when to run, so a program must stay correct if a callback never does.

Synchronous `using` declarations release owned WIT resources and call local classes’ `[Symbol.dispose]()` methods in reverse declaration order when control leaves the scope, including on return and throw.

## Arrays

- Arrays (`T[]`) are growable and track element presence separately from `T`, allocating a hole bitset when the array first gets a hole.
- Array literals preserve elisions, including trailing holes, and `delete array[i]` turns an in-bounds element into a hole. `in` reports holes as absent, while `Object.keys`, `Object.values`, `Object.entries`, and sparse-skipping array methods (such as `map`) skip holes and visit present `undefined` elements. Methods that visit every index in JavaScript (such as `find`) receive `undefined` at holes.
- `map`, `slice`, `concat`, `reverse`, and casts of dynamic values (`error.cause as T[]`) preserve holes, while `sort` moves holes to the end. Spreads and iterable copies (`[...a]`, `Array.from`, `toReversed`, `toSorted`, `toSpliced`, `with`) materialize holes as `undefined`, throwing `TypeError` unless the target element type admits `undefined`.
- Reading a hole or an index outside the array yields `undefined`. Storing or passing it where the declared type excludes `undefined` throws `TypeError`.
- Writing at `length` appends. Writing at a larger array index grows the array and leaves holes between the old length and the new element. A key such as `"01"`, a negative or fractional number, `NaN`, an infinity or a number from 2³² − 1 names an ordinary property and leaves the length unchanged.
- An array stores at most 268,435,327 elements side by side. If the source spells a larger length or index, up to the limit of 2³² − 1, as in `a.length = 4294967295`, `new Array(4294967295)` or `a[2 ** 32 - 2] = 1`, the array keeps its far elements as properties and behaves as in Node.js. A larger number that is known only at run time throws `RangeError`, and so does one for an array that a built-in such as `map` or `Object.keys` returned.
- `structuredClone` preserves references within a copy. Two views of one buffer keep their offsets and share a new buffer. Cloning a function or symbol throws `DataCloneError`.
- At a WIT `list<T>` boundary, holes lower to `none` when `T` is `option<U>` and trap otherwise.
- A method such as `push` or `pop`, a write to `length` or to an index, and `delete` change a tuple as in Node, also through a dynamic value.
- An empty array (`[]`) without a declared element type takes it from every value that the program writes to the array, through any alias, function or closure. An array that receives values of different types, declared `any[]` or not, keeps each value as it is.

## Binary Data

- An `ArrayBuffer` has a fixed length, so `resizable` is always `false`. `transfer(n)` moves the bytes into a new buffer of `n` bytes and detaches the original. The views of a detached buffer have length 0, their elements read as `undefined`, and `DataView` accessors throw `TypeError`.
- The twelve typed arrays, from `Uint8Array` to `BigUint64Array` and including `Float16Array`, and `DataView` share the bytes of their buffer. Typed arrays use little-endian order. `DataView` uses big-endian order unless the last argument is `true`.
- `Math.f16round`, `Float16Array` and `setFloat16` round to the nearest half-precision number and choose the even one of two equally near.

## Strings

- Strings are UTF-8. Length and indexing count Unicode scalar values and agree with Node.js for text in the Basic Multilingual Plane. Only `charCodeAt` indexes UTF-16 code units, so past a character outside that plane its positions differ from `length` and `indexOf`: `'😀x'.length` is 2, yet `'😀x'.charCodeAt(2)` reads the `x`.
- `String.fromCharCode` and `String.fromCodePoint` retain edge surrogates so a high unit followed by a low unit forms a scalar during concatenation, padding or array joining. An isolated unit reads as U+FFFD in comparisons, searches, property keys, `charCodeAt`, JSON output and WIT strings. Lone surrogate escapes in TypeScript literals are compile errors. `isWellFormed` therefore always returns `true`, and `toWellFormed` returns the string itself.
- JSON decoding follows jq 1.8.2 for escaped surrogates. A high surrogate requires a following low surrogate, and an isolated low surrogate decodes to U+FFFD.
- Text arriving through the Canonical ABI, `JSON.parse` or `TextDecoder` is validated as UTF-8.

## Regular Expressions

- Regex literals and constant `RegExp` patterns compile to search tables ahead of time. Computed patterns and flags use the same regex compiler in the component. Search supports `g`, `i`, `s` and `u`. It rejects `d`, `m`, `v` and `y`, lookaround, backreferences and Unicode property escapes such as `\p{Letter}`.
- `test`, `exec`, `match`, `search`, `split`, `replace` and `replaceAll` support named capture groups (`.groups` on `exec` and non-global `match`), `$<name>` replacement templates and synchronous replacement callbacks.

## JSON

- `JSON.parse` decodes into the expected static target type (retaining extra object properties for serialization) or into a dynamic JSON value. Reviver callbacks are compile errors.
- A typed union accepts a JSON value if at least one member accepts the whole value. For example, `[number, string] | number[]` accepts `[1,2,3]` and rejects `[1,"x",3]`. An object keeps its extra fields even when another member would reject them.
- When several union members match, `JSON.parse` prefers one that needs no `bigint` conversion. Otherwise it chooses the lexicographically first sorted list of converted paths, comparing field names as text and array indices as numbers. For example, `{x: u64} | {y: u64}` reads `{"x":5,"y":7}` as `{x: 5n, y: 7}` in either union order.
- Typed tuples accept exactly the declared lengths. For `[number, string | undefined]` the second slot is required, so `[1]` raises a `TypeError`. Use `[number, string?]` for one or two elements and `[number, ...string[]]` for any number of strings after the first number. Every supplied element must match its position.
- Only an expected type at the `JSON.parse` call validates the document, as in `const config: Config = JSON.parse(text)`, `JSON.parse<Config>(text)` or `JSON.parse(text) as Config`. A cast (`value as T`) or typed binding of an existing dynamic value keeps the object, so identity and mutations stay shared. A later read returns what the object holds, whatever `T` declares.
- `JSON.stringify` accepts a synchronous replacer or an array of property names. The third argument sets indentation to at most ten spaces or the first ten UTF-16 code units of a string.
- A field whose type names the generated alias `u64` or `s64` keeps every digit in `JSON.parse` and `JSON.stringify`. A field declared as `bigint`, as in the record types that `gen-types` writes, rejects a JSON number, and serializing it throws `TypeError` as in Node.js.

## Dates

- `Temporal.Now.instant()` reads `wasi:clocks/system-clock@0.3.0` at nanosecond precision. `Temporal.Now.plainDateISO()`, `plainDateTimeISO()` and `timeZoneId()` default to UTC. Importing `wasi:clocks/timezone@0.3.0` in the application’s WIT world enables the host time zone: the calendar methods apply `utc-offset` at the sampled instant, `timeZoneId()` returns `iana-id`, and `none` selects UTC.
- Explicit `"UTC"` and fixed offsets such as `"+05:30"` use `wasi:clocks/system-clock@0.3.0`, and a world importing `wasi:clocks/timezone@0.3.0` also accepts the host’s own `iana-id`. Time-zone rules stay on the host. Unrecognized identifiers throw `RangeError`, and defined non-string values throw `TypeError`.
- `Date` operates in the UTC time zone. `Date.parse` and `new Date(string)` accept ISO 8601 year, year-month, date and date-time strings (offset-free strings use UTC). Malformed ISO strings return `NaN`, whereas non-ISO legacy date formats throw `RangeError`.
- `Temporal.Instant`, `Temporal.PlainDate` and `Temporal.PlainDateTime` use the ISO 8601 calendar (`calendarId` is `"iso8601"`, and non-ISO calendar annotations are rejected). `PlainDate.from` and `PlainDateTime.from` accept ISO strings, existing instances or field objects (`year`, `month`, `day` and optional `hour` through `nanosecond`) with `{ overflow: "constrain" | "reject" }`. `add` and `subtract` accept `{ years?, months?, weeks?, days? }` with optional `overflow`, and `until` and `since` accept `largestUnit` (`"day"`, `"week"`, `"month"`, `"year"`, `"auto"`).

## Exceptions

- `Error`, `TypeError`, `RangeError`, `ReferenceError` and `SyntaxError` keep `name`, `message` and `cause` through `try`, `catch` and `finally`.
- A failed implicit check produces a fresh error object when caught. Successful checks bypass the exception runtime, and explicitly thrown values retain their identity.
- An export declared with a WIT `result<T, E>` turns an uncaught exception into `err`. An uncaught exception in an export without a `result` traps, and a trap does not run pending `finally` blocks.
- A jco resource import with a WIT error type throws at the call when the host returns `err`. A host failure on an infallible import traps. For a variant error, the caught error's `message` names the case, and the adapter drops the case's owned resource handle. Reading the variant payload in guest code produces a compile error.

## Async

- An `async` function runs synchronously up to its first suspension. Every `await` resumes in a later job, including `await 0` and an `await` of an already settled promise.
- Promise reactions and `queueMicrotask` callbacks share a FIFO queue with those continuations. A job runs to completion. Jobs it enqueues go behind those already waiting. WASI 0.3 delivers independent host events in the order the host schedules them.
- A promise executor runs immediately. The first call to `resolve` or `reject` wins. Resolving a thenable reads `then` synchronously and schedules the call. Resolving a promise with itself rejects it with a `TypeError`.
- `Promise.race` forwards the first outcome. `Promise.all` returns values in input order or rejects on the first failure. `Promise.allSettled` returns one outcome record per input, also in input order.
- A synchronous export computes its result, then drains ready jobs before returning to the host. Code that can start asynchronous host work needs an async export.
- When the job queue is empty, the task runs one batch of `FinalizationRegistry` callbacks and drains the jobs that they queue. Registrations made during a batch wait for a later one. An exception from a callback leaves the export result and the other callbacks intact.
- `process.exit` ends the task. The callers of an async function that exits do not continue. Queued jobs, timers and cleanup callbacks do not run. A library export traps instead of returning, even once its result is ready.
- Commands (`wasi:cli/run`) drain pending timers and external async operations before exiting. Async library exports cancel lingering detached tasks at return. An existing rejection takes precedence, and cancellation otherwise fails the export through a compatible WIT error channel or traps.
- `ReadableStream` supports default readers (`getReader()`), `for await` loops, BYOB readers (`getReader({ mode: "byob" })` with `read(view, { min })` into a caller-provided `Uint8Array`), and explicit cancellation. `new ReadableStream()` takes no source, so its reads stay pending until the reader cancels them. `for await` over a byte stream releases the reader lock and cancels the stream on early exit, and releasing a reader lock rejects pending reads while keeping buffered chunks (plus in-flight bytes for BYOB readers) for the next reader. `Writable.toWeb` wraps `process.stdout` and `process.stderr` as Web `WritableStream`s with acknowledged writes.

## Numbers

Math transcendental functions use the portable `libm` implementation. The linker includes only the functions a component uses. Results can differ from Node or the host math library in the last bits. `Math.exp(1)` returns `Math.E` exactly.

WIT provides fixed-width integers (`u8`..`u64`, `s8`..`s64`) alongside `f32` and `f64`, while TypeScript provides `number` (IEEE 754 `f64`) and `bigint`.

| WIT type | `.d.ts` type | Guest representation |
| :--- | :--- | :--- |
| `u8`, `u16`, `u32`, `s8`, `s16`, `s32` | `number` | Refined `number` (`i32`, `i64` or `f64`) |
| `u64`, `s64` | `bigint` | `i64` at boundaries and in registers, arbitrary-width `bigint` elsewhere |
| `f32`, `f64` | `number` | `f64` |

Keeping `u8`..`s32` as `number` in generated `.d.ts` files lets guest code use standard TypeScript arithmetic while giving the compiler range information to emit integer instructions.

### Refinement Analysis

Each numeric SSA value carries an optional integer type (width, signedness) and a value interval `[min, max]`.
`ProgramFacts` propagates ranges forward through arithmetic, branches and calls (including recursion), and propagates required register widths and observation requirements backward through the same worklist to a fixed point [[1]](#ref-1).

- **Register selection**: Refined integers whose interval fits in 32 bits lower to `i32`. Wider refined integers within ±2<sup>53</sup> lower to `i64`. Every other `number` stays in `f64`, so results beyond ±2<sup>53</sup> round as in JavaScript.
- **Bitwise results**: `&`, `|`, `^`, `~`, `<<`, `>>`, and `Math.imul` produce `s32` values and `>>>` produces `u32`, lowering to `i32` instructions even for unrefined `f64` operands (converted via `ToInt32`). When every consumer needs only the low bits and the exact result lies within ±2<sup>53</sup>, feeding refined arithmetic such as `(a + b) | 0` on `u32` values stays in `i32`. A product of two `u32` values can round, so `(a * b) | 0` multiplies in `f64` first (`a = b = 4294967295` yields `0`). Uses observing the full value widen to a larger register when overflow is possible, leaving bitwise consumers to truncate at their own use.
- **`bigint` registers**: Arithmetic, bitwise operators and shifts on `bigint` compute in an `i32` or `i64` register whose range holds every result, and on the heap otherwise. A mask of up to 64 bits, as in `(h * p) & 0xffffffffffffffffn` or `BigInt.asUintN(64, h * p)`, needs only the low bits of its operand, so the whole chain stays in one register. `BigInt(number)` and `Number(bigint)` keep the register while the value is exact.
- **Register-width intermediates**: Required widths stay at register size (32 or 64 bits) during computation. Narrowing to 8 or 16 bits happens only at the WIT boundary.
- **Literals**: An integer literal adopts a required width only when its value fits. Larger literals stay in `f64` until converted at the boundary.
- **Loops**: An end that grows and can depend on itself moves to the next bound of an 8, 16, 32 or 64-bit integer, and past those it opens. Every other interval keeps its exact ends at a join point. A counter or sum that outgrows its register while its range still expands becomes an `f64` when a use observes its full value.
- **Guarded ranges**: Dominating comparisons of integral operands refine index ranges through the numeric solver’s shared arithmetic and integer bounds. Derived arithmetic and cast ranges must fit the result type. Addition and subtraction preserve one-sided bounds, while arithmetic that may produce `NaN` stays unknown.
- **Bounds checks**: A proof of `0 <= i < length`, from a comparison or by counting down from the length, permits unchecked array stores, `Uint8Array` reads, string indexing, and reads from arrays proven dense across aliases, calls, and concatenations. Array bounds proofs account for mutations through aliases. Byte-view proofs use length comparisons or constructor, copy, and subarray extents, and require the view to stay attached on every path (calls, awaits, buffer transfers, foreign operations, and BYOB reads invalidate them).

#### Type Join

Combining two operands takes the least upper bound of their refinements:

| Operands | Join | Reason |
| :--- | :--- | :--- |
| `u8`, `u16` | `u16` | Wider type of the same signedness. |
| `u8`, `s8` | `s16` | Holds both `0..=255` and `-128..=127`. |
| `u16`, `s16` | `s32` | Next signed width up. |
| `u32`, `s32` | `s64` | Next signed width up. |
| `u8`, `s32` | `s32` | Signed operand is already wider. |
| integer, unrefined `number` | `f64` | Unrefined `number` may be fractional. |

### Generated Code

```wit check=numerics
package example:numerics@0.1.0;

world numerics {
  export combine-delta: func(base: u8, delta: s8) -> s16;
  export scale-bytes: func(count: u32, stride: u32) -> u32;
}
```

```ts check=numerics
export function combineDelta(base: number, delta: number): number {
  return base + delta;
}

export function scaleBytes(count: number, stride: number): number {
  return Math.trunc((count * stride) / 1024);
}
```

Compiling this pair with `--core-only` emits:

{{#include numerics-wat.md}}

- **`combine-delta`**: The export adapter `$wit_combine_delta` masks `base` (`i32.and`) and sign-extends `delta` (`i32.extend8_s`). The sum lies in `-128..=382`, so the body adds directly in `i32`.
- **`scale-bytes`**: The product of two `u32` values can exceed 2<sup>53</sup>, so `f64.mul` rounds it as JavaScript does. `/` is floating-point division, so the division stays in `f64`.

### Boundary Conversion

- **Incoming `u8`..`s16`**: The export adapter masks `u8` and `u16` arguments and sign-extends `s8` and `s16` arguments.
- **Outgoing `u8`..`s32`**: Values convert with JavaScript typed-array semantics (`ToUint8` through `ToInt32`), truncating toward zero, mapping `NaN` and `±Infinity` to `0`, and wrapping modulo 2<sup>N</sup>. Integer and `f64` code paths produce identical results.
- **`u64`, `s64` (`bigint`)**: A direct WIT import argument also accepts a `number` literal whose value is a safe integer in the declared range. Out-of-range `bigint` returns trap at the boundary. Inside guest code, a `bigint` has arbitrary width.

```wit check=boundaries
package example:boundaries@0.1.0;

world boundaries {
  export scale8: func(a: u8, b: u8) -> u8;
  export to-u8: func(x: f64) -> u8;
  export to-s32: func(x: f64) -> s32;
  export dec-u64: func(x: u64) -> u64;
}
```

```ts check=boundaries
export function scale8(a: number, b: number): number { return a * b; }
export function toU8(x: number): number { return x; }
export function toS32(x: number): number { return x; }
export function decU64(x: bigint): bigint { return x - 1n; }
```

<!-- invoke: boundaries -->
| Call | Result | JavaScript |
| :--- | :--- | :--- |
| `scale8(200, 2)` | `144` | `new Uint8Array([400])[0]` |
| `to-u8(-1)` | `255` | `new Uint8Array([-1])[0]` |
| `to-s32(3000000000)` | `-1294967296` | `3000000000 \| 0` |
| `dec-u64(1)` | `0` | `1n - 1n` |
| `dec-u64(0)` | trap | `-1n` is outside `u64` |

## References

1. <a id="ref-1"></a>M. Stephenson, J. Babb, S. Amarasinghe. [*Bitwidth Analysis with Application to Silicon Compilation*](https://doi.org/10.1145/349299.349317). ACM PLDI, 2000.
