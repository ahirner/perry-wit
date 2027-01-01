export {};
const sparse: (number | undefined)[] = [, 3, undefined, , 1];
console.log('presence', sparse.length, 0 in sparse, 2 in sparse, Object.keys(sparse).join(','));
console.log('search', sparse.indexOf(undefined), sparse.lastIndexOf(undefined), [, ,].includes(undefined));
console.log('map', JSON.stringify(sparse.map((value, index) => index)), Object.keys(sparse.map(value => value)).join(','));
console.log('filter', JSON.stringify(sparse.filter(() => true)));
console.log('flat', JSON.stringify(sparse.flat(0)), JSON.stringify([, [, 1], [, 2, ,]].flat()));
console.log('copies', Object.keys(sparse.slice()).join(','), Object.keys(sparse.concat(sparse)).join(','));
{
  let order = "";
  const huge = {
    get length() { order += "L"; return 4294967297; },
    get 0() { order += "I"; throw new Error("index"); },
    "4294967296": "last",
  };
  const bound = (step: string, value: number) => ({ valueOf() { order += step; return value; } });
  for (const count of [4294967295, 4294967296, 4294967297]) {
    order = "";
    try { Array.prototype.slice.call(huge, bound("S", 0) as any, bound("E", count) as any); }
    catch (error) { console.log("slice-length", count, order, (error as Error).name); }
  }
  const tail = Array.prototype.slice.call(huge, -2);
  console.log("slice-tail", tail.length, Object.keys(tail).join(","), tail[1]);
  const reversed = { get length() { return huge.length; }, get 4294967296() { return huge[0]; } };
  order = "";
  try { Array.prototype.toReversed.call(reversed); }
  catch (error) { console.log("reverse-limit", order, (error as Error).name); }
  order = "";
  try { Array.prototype.toSorted.call(huge); }
  catch (error) { console.log("sort-limit", order, (error as Error).name); }
  order = "";
  try { Array.prototype.with.call(huge, bound("P", 1) as any, 7); }
  catch (error) { console.log("with-limit", order, (error as Error).name); }
}
{
  const high = Number("4294967294"), below = Number("-1");
  function set(...args: unknown[]) { return (Reflect.set as any)(...args); }
  const target = [1], receiver = [2];
  console.log("sparse-receiver", set(target, high, 9, receiver), receiver[high], receiver.length, target.length,
    set(target, 0, 3, undefined), set(target, 0, 4), target[0]);

  const sized: any = Reflect.construct(Array, [high]);
  const resized: any = JSON.parse("[7]");
  resized.length = high;
  console.log("sparse-length", sized.length, 0 in sized, resized.length, resized[0], 1 in resized);

  function write(values: number[], index: number) { values[index] = index + 2; }
  const jumps: number[] = [];
  for (let power = 1; power <= 65536; power *= 2) write(jumps, power - 2);
  console.log("sparse-writes", jumps.length, jumps[65534], jumps[below], jumps[0], Object.keys(jumps).length);
  const snapshot: number[] = structuredClone(jumps);
  jumps.length = 1;
  jumps.length = 4;
  jumps[2] = 9;
  console.log("sparse-regrow", Object.keys(jumps).join(","), JSON.stringify(jumps), high in jumps);
  const dense = [5];
  const copy = structuredClone(dense);
  copy[below] = 3;
  console.log("sparse-clone", snapshot.length, snapshot[65534], snapshot[below], 1 in snapshot, copy[below], dense[below]);

  const source: number[] = [1];
  const nested: number[][] = [source];
  const key = {};
  const memo = new WeakMap<object, number[]>();
  function lookup(found: boolean, value: number[] = nested[0]): number[] | null {
    memo.set(key, value);
    return found ? memo.get(key)! : null;
  }
  const alias = lookup(true)!;
  alias[below] = 8;
  console.log("sparse-alias", alias === source, source[below], Array.isArray(lookup(false)));

  function borrow(record: { items: number[] }): number[] { return record.items; }
  class Box {
    items: number[];
    constructor(items: number[]) { this.items = items; }
    borrow() { return this.items; }
  }
  const first = [1], second = [2];
  const field = borrow({ items: first }), member = new Box(second).borrow();
  field[below] = 3;
  member[below] = 4;
  console.log("sparse-fields", first === field, second === member, first[below], second[below]);
}
{
  const last = 2 ** 32 - 2;
  function shape(values: any[]) { return [values.length, last in values, values[last], Object.keys(values).join()].join(" "); }
  function extend(values: string[]) { values.length = 4294967295; return values.push(); }
  const far = [5, 6], full: string[] = ["a"], sized = new Array<number>(4294967295);
  far[last] = 7;
  console.log("far-elements", shape(far), far.indexOf(7, last - 3), far.lastIndexOf(7), far.slice(-2).length, far.at(-1), Object.hasOwn(far, last - 1));
  far.length = 1;
  console.log("far-truncated", shape(far), JSON.stringify(far), far.push(8), far.join());
  console.log("far-lengths", extend(full), shape(full), shape(sized));
  try { full.push("b"); } catch (error) { console.log("far-push", (error as Error).name, shape(full), (full as any)[last + 1]); }
}
console.log('materialized', Object.keys([...sparse]).join(','), Object.keys(Array.from(sparse)).join(','));
console.log('reverse', JSON.stringify(sparse.toReversed()), Object.keys(sparse.toReversed()).join(','));
console.log('sorted', JSON.stringify(sparse.toSorted((a, b) => (a ?? 0) - (b ?? 0))), Object.keys(sparse.toSorted()).join(','));
console.log('replace', JSON.stringify(sparse.with(0, 7)), Object.keys(sparse.with(0, 7)).join(','));
console.log('reduce', [, 4, , 2].reduce((a, b) => (a ?? 0) + (b ?? 0)), [, 4, , 2].reduceRight((a, b) => (a ?? 0) - (b ?? 0)));
{
  const holes: (number | undefined)[] = [1, 2];
  delete holes[0];
  delete holes[1];
  const visit = () => undefined;
  try { holes.reduce(visit); } catch (error) { console.log("holes-reduce", (error as Error).name); }
  try { holes.reduceRight(visit); } catch (error) { console.log("holes-reduce-right", (error as Error).name); }
  const numbers = [1, 2, 3];
  console.log("changing-accumulator", numbers.reduce<number | undefined>((total, value) => value === 2 ? undefined : (total ?? 0) + value, 0));
}
let visited = 0;
[, ,].findLast(value => { if (value === undefined) visited++; return false; });
console.log('visit', visited);
sparse.sort((a, b) => (a ?? 0) - (b ?? 0));
console.log('sort', JSON.stringify(sparse), Object.keys(sparse).join(','));
sparse.reverse();
console.log('reverse-in-place', JSON.stringify(sparse), Object.keys(sparse).join(','));
delete sparse[3];
sparse[0] = 9;
sparse.push(...sparse);
console.log('mutate', JSON.stringify(sparse), Object.keys(sparse).join(','));
const references: (string | undefined)[] = [, 'a', , 'b'];
for (let i = 0; i < 24; i++) references.push('x' + i);
const cloned = structuredClone(references);
console.log('clone', JSON.stringify(cloned), Object.keys(cloned).join(','), cloned === references);
const promises = [, Promise.resolve(3), , Promise.resolve(1)];
console.log('all', JSON.stringify(await Promise.all(promises)));
console.log('race', await Promise.race(promises));
const settled = await Promise.allSettled(promises);
console.log('settled', settled.map(item => item.status).join(','), settled.map(item => item.status === 'fulfilled' ? String(item.value) : 'rejected').join(','));
console.log('plain-promises', JSON.stringify(await Promise.all([, 1, , 2])));

const sparseCause: (string | undefined)[] = [, "a", undefined];
const sparseError = new Error("sparse", { cause: sparseCause });
const sparseSpread = { ...(sparseError.cause as object) };
console.log("undefined-array-cause", JSON.stringify(Object.keys(sparseError.cause as object)), JSON.stringify(Object.keys(sparseSpread)), JSON.stringify(sparseSpread), JSON.stringify(sparseError.cause));
const recordCause: { a: number; b?: number; missing?: number } = { a: 1, b: undefined };
const recordError = new Error("record", { cause: recordCause });
const recordSpread = { ...(recordError.cause as object) };
console.log("undefined-record-cause", JSON.stringify(Object.keys(recordError.cause as object)), JSON.stringify(Object.keys(recordSpread)), JSON.stringify(Object.keys({ ...recordSpread })), JSON.stringify(recordSpread));
console.log("undefined-spread-overwrite", JSON.stringify(Object.keys({ ...recordSpread, a: (recordError.cause as any).b })), JSON.stringify({ ...recordSpread, a: (recordError.cause as any).b }), JSON.stringify({ ...recordSpread, b: 2 }));
const typedCause = sparseError.cause as (string | undefined)[];
const typedRecord = recordError.cause as { a: number; b?: number; missing?: number };
const typedSpread = recordSpread as { a: number; b?: number; missing?: number };
console.log("typed-cause", typedCause.length, 0 in typedCause, 2 in typedCause, "b" in typedRecord, "missing" in typedRecord, "b" in typedSpread, "missing" in typedSpread);
// A read of a `T[]` that may have holes is `T | undefined`; a JSON one converts as a present one does.
// The array from `Object.keys` keeps what code pushes into it.
function ownKeys(self: object) {
  const keys = Object.keys(self);
  // @ts-expect-error: a JavaScript array takes a symbol, as in effect's `ownEnumerableKeys`.
  for (const key of Object.getOwnPropertySymbols(self)) keys.push(key);
  return keys;
}
const symbolKeys = ownKeys({ a: 1, [Symbol.for("s")]: 2 });
console.log("own-keys", ownKeys({ a: 1, b: 2 }).join(","), ownKeys(JSON.parse('{"c":3}')).join(","),
  symbolKeys.map((key) => typeof key).join(","), String(symbolKeys[1]));
// A binding that may be unset holds the array from `Object.keys`, as effect's
// `getIndexSignatureKeys` caches it, also once the function that sets it escapes.
function cachedKeys(input: any, tags: any) {
  let keys;
  function go(tag: any): any {
    return tag === "keys" ? (keys ??= Object.keys(input)) : tags.map(go);
  }
  return go("all");
}
console.log("cached-keys", cachedKeys(JSON.parse('{"a":1,"b":2}'), JSON.parse('["keys","keys"]')).join(","));
function describeKeys(values: number[]) { return [values.length, Object.keys(values).join(",")].join(":"); }
const belowZero: number[] = [], byHalves: number[] = [], rewound: number[] = [], strided: number[] = [], wrapped: number[] = [], shifted: number[] = [];
for (let i = -1; i < 2; i++) belowZero[i] = 7;
for (let i = 0; i < 2; i += 0.5) byHalves[i] = i;
for (let i = 0, turns = 0; i < 3; i++) { rewound[i] = i; if (turns++ < 2) i = -1.5; }
for (let i = 2; i * i < 20; i++) for (let j = i * i; j < 20; j = j + i) strided[j] = i;
for (let i = 2147483648; i < 2147483652; i++) wrapped[i | 0] = wrapped[i % 4] = i;
let position = 2;
while (position >= -1) { shifted[position--] = position; shifted[position & 5] = 9; }
console.log("counted-keys", describeKeys(belowZero), describeKeys(byHalves), describeKeys(rewound), describeKeys(strided), describeKeys(wrapped.slice(0, 4)), Object.keys(wrapped).length, describeKeys(shifted));
const boxedSlots: any[] = [1, "text", undefined, , 5];
for (const key of [0, 2, 3, 4, 5]) boxedSlots[key] = (boxedSlots[key] ?? 10) + 1;
const frozenSlots: any[] = Object.freeze([1, "text"]) as any;
let refused = "";
try { for (let i = 0; i * i < 2; i++) frozenSlots[i] = 3; } catch (error) { refused = (error as Error).name; }
console.log("boxed-slots", JSON.stringify(boxedSlots), JSON.stringify(frozenSlots), refused);
const minus = Number("-1"), half = Number("0.5"), beyond = Number("4294967295");
function keyed<T>(values: T[], first: T, second: T): string {
  values[minus] = first; values[half] = second; values[beyond] = first;
  return [values.length, Object.keys(values).join(), minus in values, delete values[half], half in values, values[minus] === first, values[beyond] === first].join(" ");
}
console.log("number-keys", keyed([1], 2, 3), keyed(["a"], "b", "c"), keyed([true], false, true), keyed([1n], 2n ** 70n, 3n), keyed([{ x: 1 }], { x: 2 }, { x: 3 }), keyed([[1]], [2], [3]), keyed([new Error("a")], new Error("b"), new Error("c")), keyed([() => 1], () => 2, () => 3), keyed<number | null | undefined>([1], null, undefined));
const kept: string[] = ["x"];
kept[minus] = "kept" + kept.length;
for (let i = 0; i < 2000; i++) kept.push("garbage" + i);
let popped = 0;
class Stack { items: number[] = []; size = 0; push(value: number) { this.items[this.size++] = value; } pop() { return this.items[--this.size]; } }
const stack = new Stack();
stack.push(4); stack.push(5);
for (let i = 0; i < 4; i++) popped = popped * 10 + (stack.pop() ?? 0);
stack.push(6);
console.log("kept-keys", kept[minus], popped, stack.size, stack.items.length, stack.items[-2], JSON.stringify({ ...stack.items }), JSON.stringify(stack.items));
{
  const values: number[] = [10, 20];
  const segments: number[][] = [values, values];
  delete segments[0];
  console.log("spread-after-delete", segments.length, 0 in segments, [1].concat(...segments.slice(1)).join());
}
{
  const defined: number[] = [1];
  Object.defineProperty(defined, "-1", { value: 42, enumerable: true, writable: true, configurable: true });
  Object.defineProperties(defined, { "-4": { value: 10 } });
  Reflect.set(defined, "-2", 7);
  Object.assign(defined, { "-3": 8 });
  console.log("defined-keys", (defined as any)[-1], -1 in defined, (defined as any)[-4], (defined as any)[-2],
    (defined as any)[-3], defined.length, Object.keys(defined).join());
  const refusals: string[] = [];
  const frozen: any = Object.freeze([1]), closed: any = Object.preventExtensions([1]);
  for (const write of [() => { frozen[-1] = 99; }, () => { closed[1.5] = 1; }]) {
    try { write(); refusals.push("stored"); } catch (error) { refusals.push((error as Error).name); }
  }
  let seen = 0;
  const watched: any = [1];
  Object.defineProperty(watched, "-1", { get() { return seen + 10; }, set(value) { seen = value; } });
  watched[-1] = 5;
  console.log("guarded-keys", refusals.join(), frozen[-1], closed[1.5], watched[-1], seen);
}
