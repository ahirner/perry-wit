// Array search, growth, copying combinators, iterable conversion and keyed collections.

interface Item {
  n: number;
}
const values: number[] = [1];
function start(): number {
  values.push(2);
  return 0;
}
const a: number[] = [1, 2];
const rest: number[] = [3, 4];
function later(): number {
  rest[0] = 8;
  return a.length;
}
function fail(): number {
  throw new Error("argument");
}
function failText(): string {
  throw new Error("argument");
}

// `includes` is SameValueZero, `indexOf` strict equality; both clamp ECMAScript start positions.
const item: Item = { n: 1 };
const other: Item = { n: 1 };
const objects: Item[] = [item];
const words: string[] = ["a", "b"];
const pair: number[] = [1, 4];
const special: number[] = [NaN, 0];
const optional: (number | undefined)[] = [undefined, NaN, 1];
const mixed: (string | number)[] = ["x", NaN];
console.log("includes-start", values.includes(2, start()));
console.log("identity", objects.includes(item), objects.includes(other), objects.indexOf(other));
console.log("strings", words.includes("b"), words.indexOf("b", -1));
console.log("positions", pair.includes(1, NaN), pair.includes(1, Infinity), pair.includes(1, -Infinity), pair.indexOf(4, -2.8), pair.indexOf(1, 0.8), pair.includes(1, -1));
console.log("special", special.includes(NaN), special.indexOf(NaN), special.includes(-0));
console.log("optional", optional.includes(NaN), optional.includes(undefined), optional.indexOf(NaN));
console.log("mixed", mixed.includes(NaN), mixed.indexOf(NaN));

// `push` evaluates every argument and spread before the receiver grows.
const pushed: number[] = [];
console.log("push-args", pushed.push(1, pushed.length), pushed[1], pushed.push());
const holder: { items: string[] } = { items: [] };
try {
  holder.items.push("first", failText());
} catch (e) {}
console.log("push-failed", holder.items.length);
console.log("push-spread", a.push(0, ...rest, later()), a[3], a[4], a[5]);
console.log("push-self", a.push(...a), a[9]);
try {
  a.push(7, ...rest, fail());
} catch {}
console.log("push-throw", a.length);
const pushedWords: string[] = ["é"];
pushedWords.push(..."🙂,x".split(","));
console.log("push-strings", pushedWords.length, pushedWords[1]);

function reduceAndForEach(items: number[]): number {
  let sum = 0;
  items.forEach((x, idx) => {
    sum += x + idx;
  });
  const prod = items.reduce((acc, x) => acc * x, 1);
  const bare = items.reduce((acc, x) => acc + x);
  return sum + prod + bare;
}
const labels = new Map<string, { label: string }>();
labels.set("k", { label: "found" });
console.log("optional-chain", labels.get("k")?.label ?? null, labels.get("missing")?.label ?? null);

{
  let receiverReads = 0;
  let argumentReads = 0;
  function lookup(value: any) { receiverReads++; return value; }
  function context() { argumentReads++; return { offset: 7 }; }
  function add(this: { offset: number }, value: number) { return this.offset + value; }
  const mapped = lookup([2, 4])?.map(add, context());
  const skipped = lookup(null)?.map(add, context());
  const absent = lookup(JSON.parse("{}")).map?.(add, context());
  console.log("optional-map", JSON.stringify(mapped), skipped, absent, receiverReads, argumentReads);
}
const nums: number[] = [2, 3, 4];
const backwards: number[] = [1, 2, 3];
console.log("reduce", reduceAndForEach(nums), backwards.reduceRight((acc, n, i, array) => {
  if (i === 2) { array.pop(); array.pop(); }
  return acc * 10 + n;
}, 0));
console.log("at", nums.at(-1), nums.at(0), nums.at(5), nums.at(NaN), nums.at(-Infinity));
console.log("find-last", nums.findLast((x) => x < 4), nums.findLastIndex((x) => x < 4), nums.findLast((x) => x > 9), nums.findLastIndex((x) => x > 9));
{
  let reads = 0;
  const source = { get length() { reads++; return 2; }, 0: 4, 1: 5 };
  for (const name of ["findLast", "findLastIndex", "some", "every", "forEach"]) {
    try { (Array.prototype as any)[name].call(source, 0); }
    catch (error) { console.log("callback-validation", name, reads, (error as Error).name); }
  }
  console.log("string-index", Array.prototype.indexOf.call("ab", "b"));
  let poisoned = { length: Symbol() };
  poisoned = { get length(): never { throw new RangeError("length"); } };
  try { Array.prototype.flatMap.call(poisoned, x => x); }
  catch (error) { console.log("replaced-length", (error as Error).message); }
  const pair = { 0: "a", 1: "b", length: 2 };
  const pop = Array.prototype.pop;
  console.log("borrowed-pop", pop.call(pair), pair[1], pair.length, Object.keys(pair).join());
  try { Uint8Array.prototype.every.call([1], () => true); }
  catch (error) { console.log("byte-brand", (error as Error).name); }
}
const shrink: number[] = [1, 2, 3];
let shrinkCalls = 0;
shrink.findLast((_v, _i, arr) => {
  shrinkCalls++;
  arr.pop();
  arr.pop();
  return false;
});
console.log("find-last-shrink", shrinkCalls);
const sparseWords: string[] = ["", "skip", "é", "猫"];
delete sparseWords[1];
console.log(sparseWords.join("💬"), sparseWords.join(undefined), sparseWords.join(""));
console.log("copies", nums.toReversed().join(","), nums.join(","), nums.slice(1, -1).join(","), nums.slice(NaN).join(","), nums.slice(0, NaN).length, [1, 2, 3, 4].slice(-1.5).join(","), [1, 2, 3].reverse().join(","));
const nested: number[][] = [[1, 2], [], [3]];
console.log("flat", nested.flat().join(","));

interface Scored {
  id: string;
  label: string;
  score: number;
}
const items: Scored[] = [
  { id: "i1", label: "alpha", score: 10 },
  { id: "i2", label: "beta", score: 20 },
  { id: "i3", label: "gamma", score: 30 },
];
const byLabel = new Map(items.map((c) => [c.label, c]));
console.log("map-from-entries", byLabel.size, byLabel.get("beta")?.score);
function fromDefault(value: number, index: number, offset = 5): number {
  return value + index + offset;
}
console.log("array-from", Array.from({ length: 4 }, (_v, i) => i * 2).join(","), Array.from(new Set(["x", "y", "x"]), (s) => s.toUpperCase()).join(","), Array.from([1], fromDefault).join(","));
const fromArray: number[] = [1, 2];
const fromSet = new Set([1, 2, 3]);
console.log("array-from-live", Array.from(fromArray, (value, index, source?: number[]) => {
  if (index === 0) fromArray.push(3);
  return value * 10 + index + (source === undefined ? 0 : 1000);
}).join(","), Array.from(fromSet.values(), (value, index) => {
  if (index === 0) { fromSet.delete(2); fromSet.add(4); }
  return value * 10 + index;
}).join(","));
const fromShrinking: number[] = [1, 2, 3];
console.log("array-from-shrink", Array.from(fromShrinking, (value) => {
  fromShrinking.pop();
  return value;
}).join(","));
const [first, second, ...tail] = ["head", "second", "t1", "t2", "t3"];
const [only, missing = "def", ...emptyRest] = ["only"];
console.log("rest-destructuring", first, second, tail.join(":"), only, missing, emptyRest.length);
const series = [10, 20, 30, 20, 10];
console.log("last-index", series.lastIndexOf(20), series.lastIndexOf(99), series.lastIndexOf(20, 2));
console.log("last-index-bounds", series.lastIndexOf(10, undefined), series.lastIndexOf(10, NaN), series.lastIndexOf(20, -2), series.lastIndexOf(20, -Infinity), series.lastIndexOf(20, Infinity));
console.log("with", series.with(1, 99).join(","), series.join(","), series.with(-1, 77).join(","));
console.log("math-spread", Math.max(...series), Math.min(...series), Math.max(1, 5, 3, 9, 2));
let visited = 0;
outer: for (let i = 0; i < 5; i++) {
  for (let j = 0; j < 5; j++) {
    if (i === 2 && j === 1) break outer;
    visited += 1;
  }
}
console.log("labeled-break", visited);
const sA = new Set(["a", "b", "c"]);
const sB = new Set(["b", "d"]);
console.log("set-algebra", [...sA.difference(sB)].join(","), [...sA.intersection(sB)].join(","), [...sA.union(sB)].join(","), [...sA.symmetricDifference(sB)].join(","));
console.log("set-relations", new Set(["a", "b"]).isSubsetOf(sA), sB.isSubsetOf(sA), sA.isSupersetOf(new Set(["a"])), sA.isDisjointFrom(new Set(["z"])));
{
  const log: string[] = [];
  const other = {
    get size() { log.push("size"); return 2; },
    get has() { log.push("has"); return (key: string) => key === "b"; },
    get keys() { log.push("keys"); return () => ["d", "b"].values(); },
  };
  console.log("set-like-operand", [...sA.intersection(other)].join(","), [...sA.union(other)].join(","), log.join(","));
  const liveU = new Set(["a"]);
  const liveS = new Set(["a"]);
  const mutU = { size: 1, has: () => false, keys() { liveU.add("m"); return ["b"].values(); } };
  const mutS = { size: 1, has: () => false, keys() { liveS.add("m"); return ["b"].values(); } };
  console.log("set-like-mutate-keys", [...liveU.union(mutU)].join(","), [...liveS.symmetricDifference(mutS)].join(","));
}
{
  class Total {
    value: number;
    constructor(count: number, price: string) { this.value = count * Number(price); }
  }
  const bounds: [number, number] = [4, 9];
  const line: [number, string] = [3, "8"];
  console.log("tuple-spread", Math.max(...bounds), new Total(...line).value);
}
{
  const events: string[] = [];
  function* entries() {
    try {
      yield { get 0() { events.push("key"); return "k"; }, get 1() { events.push("value"); return 1; } };
      yield 42;
    } finally { events.push("close"); }
  }
  try {
    // @ts-expect-error The extra argument runs before Map consumes the invalid entry.
    new Map(entries(), events.push("extra"));
  } catch (e) {
    console.log("invalid-entry", e instanceof TypeError, events.join(","));
  }
  const first = () => 1, second = () => 2;
  const mixed = new Map([[1 as number | string, first], ["k", second]]);
  const alias = mixed;
  alias.set(1, () => second() + 1);
  console.log("map-functions", mixed.size, mixed.get("k") === second, mixed.get(1)!());
}
{
  const changing = new Map<number, string>([[1, "a"], [2, "b"]]);
  const visited: string[] = [];
  function visit(this: { label: string }, value: string, key: number, owner: Map<number, string>) {
    visited.push(this.label + value + key);
    if (key === 1) { owner.delete(2); owner.set(3, "c"); }
  }
  Object.defineProperty(visit, "call", { value() { throw new Error("own call"); } });
  changing.forEach(visit, { label: "map" });
  console.log("map-for-each", visited.join(","));
}
{
  const owner = new Map<number, string>([[1, "one"], [2, "two"]]);
  const box: any = JSON.parse("{}");
  box.owner = owner;
  box.set = new Set([1, 2]);
  const cursor = box.owner.values();
  const first = cursor.next().value;
  owner.delete(2);
  owner.set(3, "three");
  const typed = owner.entries();
  box.cursor = typed;
  console.log("shared-map-cursor", box.cursor.next().value.join(","), typed.next().value!.join(","), box.cursor.next().done);
  console.log("collection-cursors", first, cursor.next().value, cursor.next().done,
    box.owner.keys().next().value, box.set.entries().next().value.join(","),
    box.owner.entries === box.owner[Symbol.iterator], box.set.keys === box.set.values);
  console.log("delete-collection", box.owner.delete(3), box.owner.delete(3), owner.size, box.set.delete(1), box.set.has(1));
  const active = owner.keys();
  active.next();
  box.owner.clear();
  owner.set(4, "four");
  box.set.clear();
  console.log("clear-collection", active.next().value, box.owner.size, owner.get(4), box.set.size);
}
{
  const owner = new Map<number | string, { value: number }>();
  const members = new Set<{ value: number }>();
  const first = { value: 1 }, second = { value: 2 };
  const box: any = JSON.parse("{}");
  box.owner = owner;
  box.members = members;
  const same = box.owner.set(-0, first).set("k", second) === owner;
  box.owner.set(0, second);
  console.log("insert-collection", same, 1 / Number(owner.keys().next().value), owner.size, owner.get(0) === second,
    owner.get("k") === second, box.members.add(first).add(first) === members, members.has(first), members.size);
}
let groupReads = 0;
// @ts-expect-error JavaScript evaluates extra arguments to Map.groupBy.
const grouped = Map["groupBy"](items, (entry) => (entry.score >= 20 ? "high" : "low"), groupReads++);
console.log("group-by", grouped.get("low")?.length, grouped.get("high")?.length, groupReads);
{
  const log: string[] = [];
  function* keys() {
    try { yield 1; yield 2; } finally { log.push("close"); }
  }
  try {
    const group = Map.groupBy;
    group(keys(), (value: number) => { throw new Error(String(value)); });
  } catch (error) {
    log.push((error as Error).message);
  }
  console.log("group-by-close", log.join(","));
}
{
  const map = new WeakMap<object, number>();
  const set = new WeakSet<object>();
  const box: any = JSON.parse("{}");
  box.map = map;
  box.set = set;
  const key = { value: 1 };
  const same = box.map.set(key, 2) === map && box.set.add(key) === set;
  const errors: string[] = [];
  for (const invoke of [() => box.map.set(1, 2), () => box.set.add(1),
    () => box.map.get.call(set, key), () => box.set.has.call(map, key)]) {
    try { invoke(); } catch (error) { errors.push((error as Error).message); }
  }
  console.log("weak-collection", same, map.get(key), set.has(key), box.map.has({ value: 1 }),
    box.set.delete(key), set.has(key), box.map instanceof WeakMap, box.map instanceof WeakSet,
    box.map[Symbol.toStringTag], box.set[Symbol.toStringTag], errors.join(","));
}
{
  const target = { value: 1 };
  const ref: WeakRef<{ value: number }> = new WeakRef(target);
  const deref = WeakRef.prototype.deref;
  const symbol = Symbol("local");
  const callback = () => target;
  target.value++;
  console.log("weak-ref", ref.deref() === target, ref.deref()?.value,
    deref.call(ref) === target, new WeakRef(symbol).deref() === symbol,
    new WeakRef(Symbol.iterator).deref() === Symbol.iterator, new WeakRef(callback).deref() === callback,
    ref instanceof WeakRef, Object.prototype.toString.call(ref));
  ref.deref = () => undefined;
  console.log("weak-ref-override", ref.deref(), deref.call(ref) === target);
  const other: WeakRef<{ name: string }> = new WeakRef({ name: "x" });
  const pick = (own: boolean) => JSON.stringify((own ? ref : other).deref());
  console.log("weak-ref-union", pick(true), pick(false));
  const ctor = function() {}.bind(null);
  let reads = 0;
  Object.defineProperty(ctor, "prototype", { get() {
    if (++reads === 2) throw new RangeError();
    return Array.prototype;
  } });
  const derived = Reflect.construct(WeakRef, [target], ctor);
  console.log("weak-ref-prototype", Object.getPrototypeOf(derived) === Array.prototype,
    deref.call(derived) === target, reads);
  for (const value of [0, target]) {
    try { Reflect.construct(WeakRef, [value], ctor); }
    catch (error) { console.log("weak-ref-construction", (error as Error).name, reads); }
  }
  const order: string[] = [];
  const observed = function() {}.bind(null);
  Object.defineProperty(observed, "prototype", { get() { order.push("prototype"); return Promise.prototype; } });
  Reflect.construct(Promise, [() => { order.push("executor"); }], observed);
  const ordered = (name: string) => ({ valueOf() { order.push(name); return 1; } });
  Reflect.construct(Number, [ordered("value")], observed);
  const buffer = Reflect.construct(ArrayBuffer, [ordered("length")], observed);
  Reflect.construct(Uint8Array, [buffer, ordered("offset")], observed);
  try { Reflect.construct(Uint16Array, [-1], observed); }
  catch (error) { order.push((error as Error).name); }
  console.log("construction-order", order.join());
  for (const invalid of [() => (WeakRef as any)(target), () => new WeakRef(1 as any),
    () => new WeakRef(Symbol.for("registered")),
    () => deref.call(Object.create(WeakRef.prototype))]) {
    try { invalid(); } catch (error) { console.log("weak-ref-error", error instanceof TypeError); }
  }
}
{
  const registry = new FinalizationRegistry<string>(() => {});
  const target = {};
  const token = Symbol("group");
  const unregister = FinalizationRegistry.prototype.unregister;
  const impostor = Object.create(registry);
  Object.defineProperty(impostor, Symbol.toStringTag, { get() { throw new Error("read tag"); } });
  console.log("registry", Object.prototype.toString.call(registry),
    registry.register(target, "first", token), registry.register(Symbol("local"), "second", token),
    registry.register(target, "third", target), unregister.call(registry, token),
    registry.unregister(token), registry.unregister(target));
  for (const invalid of [() => (FinalizationRegistry as any)(() => {}),
    () => new FinalizationRegistry(0 as any), () => registry.register(Symbol.for("key"), "value"),
    () => registry.register(target, target as any), () => registry.register(target, "value", null as any),
    () => registry.unregister(Symbol.for("registered")), () => unregister.call(impostor, target),
    () => unregister.call(Object.create({ [Symbol.toStringTag]: "Custom" }), target)]) {
    try { invalid(); } catch (error) { console.log("registry-error", error instanceof TypeError, (error as Error).message); }
  }
}
const original = { a: 1, nested: [2, 3] };
const cloned = structuredClone(original);
original.a = 99;
original.nested.push(4);
console.log("structured-clone", cloned.a, cloned.nested.join(","));

interface Point { x: number; y: number }
function makePoint(i: number): Point {
  return { y: i * 2, x: i };
}
function recordArrayLoop(x: number): number {
  const items: Point[] = [];
  for (let i = 0; i < x; i++) {
  items.push(makePoint(i));
  }
  let sum = 0;
  for (let k = 0; k < items.length; k++) {
  const point = items[k];
  point.x = point.x + 1;
  sum = (sum + point.x + point.y) % 1000003;
  }
  const pair: number[] = [sum, x];
  pair[1] = pair[0];
  pair[2] = 5;
  return pair[1] + pair[2];
}
for (const x of [0, 3, 100, 5000]) console.log("record-array-loop", x, recordArrayLoop(x));

function inferredOptionalElements(x: number): number {
  const bytes = new Uint8Array([7]);
  const a = [bytes[x], 11];
  const b = [13, bytes[x]];
  if (a[0] === undefined && b[1] === undefined) { return a[1] + b[0]; }
  return a[0] + b[1];
}
for (const x of [0, 1]) console.log("inferred-optional", x, inferredOptionalElements(x));

function bytesLength(view: Uint8Array) { return view.length; }
function backingBuffer(view: Uint8Array) { return view.buffer; }
function backingLength(view: Uint8Array) { return backingBuffer(view).byteLength; }
function lastByteIndex<T extends ArrayLike<number>>(view: T, limit: number) {
  return view.length - 1 <= limit ? view.length - 1 : -1;
}
const byteWindow = new Uint8Array([10, 20, 30, 40]).subarray(1, 3);
console.log("inferred byte view", bytesLength(byteWindow), byteWindow.byteOffset, byteWindow.byteLength, backingLength(byteWindow), lastByteIndex(byteWindow, 1), lastByteIndex(byteWindow, 0));

const gapValues: number[] = [1, 4];
const [gapFirst, , gapMissing = 7] = gapValues;
const [tupleText, tupleCount] = ["ok", 3] as [string, number];
console.log("destructuring-gaps", gapFirst, gapMissing, tupleText, tupleCount);

interface Parent<T> { value: T }
interface Child extends Parent<number> { extra: number }
type Rows<T> = ReadonlyArray<T>;
interface RowList<T> extends Rows<T> {}
interface NumberRows extends RowList<number> {}
function firstRow(values: NumberRows) { return values[0]; }
console.log("inherited-array", firstRow([23, 42]));

function nestedCollections() {
    if (false) { const skipped = new Map<number, boolean>(); }
    return new Map<string, Set<number>>([['key', new Set<number>([3])]]);
}
function nestedConstructorInference(n: number): number {
    const shapes = new Map<string, {value:number}>();
    shapes.set("a", {value:n});
    const inferred = new Set([3, 4]);
    const inferredMap = new Map([[1, 2], [3, 4]]);
    const values = nestedCollections();
    const pair: Child = {value: n, extra: values.size};
    return pair.value + pair.extra + inferred.size + inferredMap.size;
}
for (const n of [0, 7]) console.log("nested-constructors", nestedConstructorInference(n));

function byCode<T extends { code: string }>(values: T[]): Map<string, T> {
  return new Map(values.map(value => [value.code, value] as const));
}
const weights = byCode([{ code: "b", weight: 1 }, { code: "a", weight: 2 }]);
for (const [code, value] of [...weights.entries()].toSorted(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)) {
  console.log(code, value.weight);
}

function palette(warm: boolean, extra: [string, string][]) {
  let colors: [string, string][] = [];
  colors = warm ? [["top", "red"], ...extra] : [["base", "blue"], ...extra];
  return JSON.stringify(colors);
}
console.log("tuple-spread", palette(true, [["edge", "green"]]), palette(false, []));

function pitches(layers: { label: string; notes: number[] }[], label: string) {
  const notes = layers.find(layer => layer.label === label)?.notes ?? [];
  return notes.map(note => note + 1).join(",");
}
console.log("fallback-array", pitches([{ label: "alto", notes: [2, 4] }], "alto"), pitches([], "bass"));

function alphabet(keys: string[]) {
  const letters = new Map(keys.map(key => [key, key.toUpperCase()]));
  const result: string[] = [];
  for (const [key, letter] of letters) result.push(key + letter);
  return result.join(",");
}
console.log("mapped-entries", alphabet(["b", "a"]));

function factorial(n: number): number {
  return n <= 1 ? 1 : n * factorial(n - 1);
}
console.log("named-recursive-callback", [1, 2, 3, 4].map(factorial).join(","));

const filled: number[] = [];
for (let i = 0; i < 4; i++) filled[i] = i + 1;
const gaps: number[] = [];
for (let i = 0; i < 4; i += 2) gaps[i] = i;
const aliasedFill: number[] = [];
const alsoMixed = aliasedFill;
for (let i = 0; i < 4; i++) { alsoMixed.push(9); aliasedFill[i] = i; }
console.log("indexed fill", filled.join(","), gaps.join(","), aliasedFill.join(","));

// A dynamic array's elements and length take data definitions and length writes.
{
  const dynamic: any = JSON.parse("[1,2,3]");
  Object.defineProperty(dynamic, "0", { value: 9 });
  Object.defineProperty(dynamic, "5", { value: 6, enumerable: true, writable: true, configurable: true });
  const grown = dynamic.length;
  Object.defineProperty(dynamic, "length", { value: 4 });
  const defined = JSON.stringify(dynamic);
  dynamic.length = 2;
  console.log("array-define", grown, defined, dynamic.length, JSON.stringify(dynamic));
  try { dynamic.length = -1; } catch (error) { console.log("array-length", (error as Error).name); }
}

// indexOf and lastIndexOf compare as === does, also a record read through dynamic aliases, and
// a method of a record inside an array stays callable once the array is dynamic.
{
  const record = { n: 1 };
  const aliases: any = JSON.parse("{}");
  aliases.first = record;
  aliases.second = record;
  const seen: any[] = [aliases.first];
  const counter = { n: 4, next() { return this.n + 1; } };
  aliases.nested = [[counter]];
  console.log("array-index-identity", seen.indexOf(aliases.second), seen.lastIndexOf(aliases.second),
    seen.includes(aliases.second), seen.indexOf({ n: 1 }), aliases.nested[0][0].next());
}

// A two-element literal is a tuple whose methods and conversions see its elements, and a tuple
// that meets an array of another length widens to an array.
function tupleShape(long: boolean) { const v = long ? ["b", 2, 3] : ["a", 1]; return v.join(); }
function maybeTuple(present: boolean): [string, number] | undefined { return present ? ["q", 7] : undefined; }
function tupleLabel(): string { return "x"; }
{
  const t: [string, number] = ["a", 2];
  const inferred = ["a", 2];
  const kinds = [typeof tupleLabel, tupleLabel()];
  let joined = "";
  for (const part of kinds) joined += part;
  console.log("tuple-methods", t.join("-"), t.concat(["z"]).join(), String(t.at(-1)), t.toString(), JSON.stringify(t),
    JSON.stringify([t.map((x) => typeof x), t.filter((x) => typeof x === "number"), t.find((x) => x === 2),
      t.some((x) => x === "a"), t.reduce((acc: string, x) => acc + x, ""), t.toReversed(), t.with(0, "z")]),
    inferred.indexOf(2), inferred.includes("a"), inferred.slice(1).join(), tupleShape(true), tupleShape(false),
    String(maybeTuple(true)?.join("-")), String(maybeTuple(false)?.join()), [...maybeTuple(true)!, 3].join(), kinds.join(), joined);
}

// `++` and `--` of an element read, convert and write it: a dynamic value converts as a number
// does, a byte wraps, and a bigint steps by one.
{
  const parsed: any = JSON.parse('{"n":1,"s":"4"}');
  parsed["n"]++;
  parsed["s"]++;
  parsed["z"]--;
  const bytes = new Uint8Array(2);
  bytes[0]++;
  bytes[1]--;
  const stepped = ++bytes[0];
  const counts = [1];
  counts[0]++;
  const before = counts[0]--;
  const dict: Record<string, number> = {length: 1};
  console.log("length updates", counts["length"]++, counts[1], --counts.length,
    dict.length++, ++dict["length"], dict.length);
  const fields = {a: 1, b: 3};
  let conversions = 0;
  const key = { toString() { return ++conversions === 1 ? "a" : "b"; } };
  console.log("computed update", fields[(console.log("key"), key as unknown as keyof typeof fields)]++, fields.a, fields.b, conversions);
  const inserted: any[] = [];
  inserted["0"] = 1;
  const zero = { toString() { return "0"; } };
  inserted[zero as any] = true;
  let lengths = 0;
  inserted.length = { valueOf() { return ++lengths === 1 ? 4294967297 : 1; } } as any;
  console.log("array keys", inserted[0], lengths, inserted.length);
  const big = { b: 1n };
  big.b++;
  let local = 1n;
  local++;
  --local;
  const previous = local++;
  console.log("element-updates", JSON.stringify(parsed), String(parsed.z), Array.from(bytes).join(), stepped,
    counts[0], before, String(big.b), String(local), String(previous));
}

// An array converts to text as `join()` does, also nested and with absent elements, a byte
// array lists its bytes for `Array.from`, a spread and `for...of`, and `concat` makes an array
// whose element also holds the arguments'.
{
  const nested: number[][] = [[1], [2, 3]];
  const bytes = new Uint8Array([1, 2, 3]);
  let sum = 0;
  for (const byte of bytes) sum += byte;
  const spread: number[] = [0, ...bytes];
  const pair = (x: number): number[] => [x, x + 1];
  console.log("array-conversions", [1, 2].toString(), String(nested), ["a", undefined, null].toString(),
    [1].concat(2, [3, 4]).join(), Array.from(bytes).join(), Array.from(bytes, (b) => b * 2).join(),
    Array.from(new Uint8Array(0)).length, sum, spread.join(), Math.max(...bytes), [...bytes].join(),
    (pair(7) as (number | string)[]).concat(["a"], 8).join());
}

// An array annotated with a function type holds the functions that code pushes into it later,
// each with the variables of its own iteration.
{
  const calls: (() => number)[] = [];
  for (let j = 0; j < 3; j++) calls.push(() => j);
  const literal = [() => 1];
  literal.push(() => 2);
  console.log("function-arrays", calls.map((call) => call()).join(), calls.length, literal[1]());
}

// `new Uint8Array(source)`, `Uint8Array.from(source, map, self)` and `%TypedArray%.from` on
// another constructor read an object as %TypedArray%.from does: an iterable's values all before
// the first is mapped and converted, an array-like's elements as they are written. An
// ArrayBuffer is neither for `from`, and Array.from evaluates its `this` argument.
{
  const log: string[] = [];
  function* counted(): any {
    try {
      for (let i = 1; i <= 2; i++) {
        log.push("yield" + i);
        yield i;
      }
    } finally {
      log.push("finally");
    }
  }
  const show = (bytes: Uint8Array): string => Array.from(bytes).join();
  const mapped = Uint8Array.from(counted(), (v: number) => {
    log.push("map" + v);
    return v * 2;
  });
  const source = [1, 2, 3];
  const snapshot = Uint8Array.from(source, (v: number, k: number) => {
    source[k + 1] = 9;
    return v;
  });
  const like: any = JSON.parse('{"length":3,"0":1,"1":2,"2":3}');
  const live = Uint8Array.from(like, (v: any, k: number) => {
    like[k + 1] = 9;
    return v;
  });
  const objects: any[] = [{ valueOf() { objects[1] = 7; return 1; } }, 2];
  const converted = show(new Uint8Array(objects)) + "/" + show(Uint8Array.from(objects));
  const scaled = Uint8Array.from([1, 2], function (this: any, v: number) { return v + this.k; }, { k: 10 });
  class Short extends Uint8Array {
    constructor(length: number) {
      super(length > 0 ? length - 1 : 0);
    }
  }
  const failures: string[] = [];
  for (const make of [() => Uint8Array.from(null as any), () => Short.from(counted())]) {
    try {
      make();
    } catch (error) {
      failures.push((error as Error).message);
    }
  }
  const sources = [show(new Uint8Array(new Set([1, 2]) as any)), show(Uint8Array.from("12")),
    show(new Uint8Array(["1", "2"] as any)), new Uint8Array("3" as any).length, new Uint8Array(null as any).length,
    Uint8Array.from(5 as any).length, Uint8Array.from(new ArrayBuffer(4) as any).length];
  console.log("byte-sources", show(mapped), show(snapshot), source.join(), show(live), converted, show(scaled),
    sources.join("|"), failures.join("|"), Array.from([1], (v: number) => v, log.push("this")).join(), log.join());
}
{
  const rows = [{ x: 1 }], grid = [[1, 2], [3]], mixed: (string | number[])[] = ["a", [1, 2]];
  const holes: ({ x: number } | undefined)[] = [, { x: 1 }, undefined];
  const pair: [number, { y: string }] = [1, { y: "a" }];
  const [rowsCopy, gridCopy, mixedCopy, holesCopy, pairCopy] = [structuredClone(rows), structuredClone(grid), structuredClone(mixed), structuredClone(holes), structuredClone(pair)];
  rowsCopy[0]!.x = 2;
  gridCopy[0]![0] = 9;
  (mixedCopy[1] as number[])[0] = 7;
  holesCopy[1]!.x = 4;
  pairCopy[1].y = "b";
  console.log("structured-clone-elements", rows[0]!.x, grid[0]![0], JSON.stringify(mixed), holes[1]!.x, pair[1].y, 0 in holesCopy, 2 in holesCopy, 
    JSON.stringify(rowsCopy), JSON.stringify(gridCopy), JSON.stringify(mixedCopy), JSON.stringify(pairCopy));
  const assigned: number[] = [1, 2], defined: number[] = [3, 1, 2], written: number[] = [4, 5];
  Object.assign(assigned, { join: () => "own" });
  Object.defineProperty(defined, "slice", { value: () => 43 });
  (written as any).map = () => "map";
  const [first, second] = [holes, rows];
  console.log("destructured-holes", 0 in first, 1 in first, 1 in second);
  const tail: number[] = [3, 1, 2].slice(1);
  tail.push(5);
  console.log("own-array-members", assigned.join(), defined.slice(1) as any, written.map(x => x) as any, defined.sort((a, b) => a - b).join(), tail.join());
}
{
  const numbers: number[] = [1, 2];
  const names: string[] = ["x"];
  const either: number[] | string[] = numbers.length > 1 ? numbers : names;
  numbers.push(5);
  let later: number[] | string[] = numbers;
  later = names;
  names.push("y");
  console.log("lists-that-meet", either.length, either.join(), later === names, later.map(String).join("|"), names.join("-"));
  const mixed = new Map<string, any>();
  const list: number[] = [];
  mixed.set("list", list);
  mixed.set("text", "q");
  list.push(1);
  mixed.get("list").push("z");
  const values = new Set<any>([1]);
  values.add("s");
  console.log("any-entries", JSON.stringify(list), mixed.get("list") === list, mixed.get("text").length, [...values].join());
}
{
  const show = (rows: any[][]): string => rows.map(row => row.join()).join("|");
  const numbers = [[1]], texts = [["x"]];
  const before = show(numbers) + show(texts);
  numbers.push([2]); (numbers[0] as any).push("z"); texts.push(["y"]);
  const entries = new Map([["k", [1, 2]]]), list = [3, 4];
  entries.set("k", list);
  (list as any)[0] = "text";
  console.log("nested-arrays", before, show(numbers), show(texts), entries.get("k")!.join());
}
