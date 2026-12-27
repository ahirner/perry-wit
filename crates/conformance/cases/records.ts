// Records, narrowing, generics, spread/destructuring, parameters, function values and classes.

interface Row {
  name: string;
}
interface Native {
  rows: Array<{ row: Row | null }>;
}
interface Boundary {
  rows: Array<{ row: Row | null | undefined }>;
}
function widen(value: Native): Boundary {
  return value;
}
// Widening a closed aggregate keeps aliasing and `null` distinct from `undefined`.
const native: Native = { rows: [{ row: null }, { row: { name: "before" } }] };
const boundary = widen(native);
const nullBefore = boundary.rows[0].row === null;
const undefinedBefore = boundary.rows[0].row === undefined;
const assertedRow = boundary.rows[0].row!;
console.log("non-null-assertion", assertedRow === null);
{
  const pair = { x: 1, y: 2 };
  let key = "x";
  pair[key as keyof typeof pair] = JSON.parse("true");
  console.log("computed field", pair.x, pair.y);
  console.log("deleted", Reflect.deleteProperty(pair, key), pair.x, key in pair, Object.keys(pair).join());
  Reflect.defineProperty(pair, key, { value: undefined, writable: true, enumerable: true, configurable: true });
  console.log("present", pair.x, key in pair, Object.keys(pair).join());
}
const counts: Record<string, number> = {a: 1};
const key = "a";
(counts[key] as number) += 2;
console.log("asserted-update", (counts[key] as number)++, counts[key]);
boundary.rows[1].row!.name = "changed";
const aliasName = native.rows[1].row!.name;
native.rows[0].row = { name: "new" };
const reverseAlias = boundary.rows[0].row!.name;
boundary.rows[2] = { row: null };
for (let i = 0; i < 10000; i++) {
  const scratch: Native = { rows: [{ row: { name: "temporary" } }] };
}
console.log("widening", nullBefore, undefinedBefore, aliasName, reverseAlias, native.rows.length, native.rows[2].row === null);

type Choice = { tag: "text"; val: string } | { tag: "number"; val: number };
function size(value: Choice): number {
  try {
    if (value.tag === "text") return value.val.length;
    return value.val + 1;
  } finally {
    const ignored = 0;
  }
}
function presentRecord(value: { n: number } | null | undefined): number {
  return value ? value.n : 10;
}
// An `undefined` test narrows only the path it compares, not the other branch's value.
function guardedOther(guard: number | undefined, value: number | undefined) {
  return guard !== undefined ? value : 0;
}
interface Options {
  query?: { search?: string };
}
function label(options: Options): string {
  return options.query?.search?.trim().toLowerCase() ?? "";
}
function checked(options: Options, visits: number[]): Options {
  visits.push(1);
  return options;
}
const visits: number[] = [];
const chained = checked({ query: { search: " OK " } }, visits).query?.search?.trim().toLowerCase() ?? "";
console.log("narrowing", size({ tag: "text", val: "abc" }), size({ tag: "number", val: 4 }), presentRecord({ n: 7 }), presentRecord(null), presentRecord(undefined), guardedOther(1, undefined), guardedOther(1, 2));
console.log("optional-chain", JSON.stringify(label({})), JSON.stringify(label({ query: {} })), chained, visits.length);

type A = { tag: "a"; val: number };
type B = { tag: "b"; val: string };
type C = { tag: "c"; val: boolean };
type ABC = A | B | C;
type OnlyAB = Exclude<ABC, C>;
type JustA = Extract<ABC, { tag: "a" }>;
type DefiniteString = NonNullable<string | null | undefined>;
function checkVariant(x: ABC): number {
  if (x.tag === "a" && x.val > 5) return x.val;
  if (x.tag !== "b" || x.val.length === 0) return 0;
  return x.val.length;
}
let blank = "";
let filledText = "primary";
const s1: DefiniteString = blank || "fallback";
const s2: DefiniteString = filledText || "fallback";
const s3: DefiniteString = filledText && "right";
const s4: DefiniteString = blank && "right";
const ab: OnlyAB = { tag: "a", val: 9 };
const ja: JustA = { tag: "a", val: 3 };
console.log("utility-types", s1, s2, s3, JSON.stringify(s4), checkVariant(ab), ja.val, checkVariant({ tag: "b", val: "hi" }));

interface Item {
  n: number;
}
interface Pair<Item, Other = Item> {
  a: Item;
  b: Other;
}
interface Page<T> {
  items: T[];
  next: string | null;
}
interface Base<T> {
  value: T;
}
interface Entry<T = string> extends Base<T> {}
type Box<T> = { item: T };
interface Link<T> {
  value: T;
  next: Link<T> | null;
}
function firstLength(page: Page<Entry>): number {
  const items = page.items;
  return items[0].value.length;
}
function unbox(box: Box<number>): number {
  return box.item;
}
const generic: Pair<string, Item> = { a: "x", b: { n: 17 } };
const defaults: Pair<string> = { a: "a", b: "bc" };
const link: Link<number> = { value: 3, next: null };
console.log("generics", generic.b.n, defaults.b.length, firstLength({ items: [{ value: "hello" }], next: null }), unbox({ item: 2 }), link.value);

interface Product {
  id: number;
  name: string;
  plu: string;
  price?: number;
}
type SelectedProduct = Required<Partial<Pick<Product, "id" | "price">>>;
type PriceIndex<T = number> = Record<string, T>;
type MaybeSelected = SelectedProduct | null | undefined;
function selectedPrice(value: MaybeSelected): number {
  return value == null ? -1 : value.id + value.price;
}
function indexedPrice(values: PriceIndex): number {
  return Object.values(values).reduce((sum, price) => sum + price, 0);
}
console.log("resolved-views", selectedPrice({ id: 7, price: 13 }), selectedPrice(null), selectedPrice(undefined), indexedPrice({ first: 2, second: 3 }));
interface Triple {
  a: number;
  b: number;
  c?: number;
}
function sumTriple({ a, b: second, c = 10 }: Triple): number {
  return a + second + c;
}
const base: Product = { id: 1, name: "Soup", plu: "100", price: 500 };
const updated: Product = { ...base, plu: "200" };
const { id, name: renamed, price = 0, ...productRest } = updated;
console.log("spread", JSON.stringify(updated), base.plu, id, renamed, price, productRest.plu);
console.log("rest-delete", Reflect.deleteProperty(productRest, "plu"), "plu" in productRest, updated.plu);
const triples: Triple[] = [{ a: 1, b: 2 }, { a: 3, b: 4, c: 5 }];
let total = 0;
for (const { a, b: beta, c = 10 } of triples) total += a + beta + c;
console.log("destructuring", total, triples.map(({ a, b, c = 1 }) => a * 10 + b + c).join(","), sumTriple({ a: 2, b: 3 }), sumTriple({ a: 2, b: 3, c: 4 }));
const withP: { p?: number } = { p: 1 };
const explicitUndef: { p?: number } = { p: undefined };
const omitted: { p?: number } = {};
const overUndef = { ...withP, ...explicitUndef };
const overOmitted = { ...withP, ...omitted };
const copyOmitted = { ...omitted };
const partial: { p?: number; q: number } = { q: 1 };
const { q, ...restOmitted } = partial;
const nullableA: { p: number | null } = { p: 1 };
const nullableB: { p: number | null } = { p: null };
console.log("presence", overUndef.p, "p" in overUndef, overOmitted.p, "p" in overOmitted, "p" in omitted, "p" in copyOmitted, Object.keys(copyOmitted).length);
console.log("rest-presence", q, "p" in restOmitted, Object.keys(restOmitted).length, { ...nullableA, ...nullableB }.p);

{
  let keys = 0, reads = 0;
  function select() { keys++; return "x"; }
  const source: any = { get x() { return ++reads; }, y: 2, z: 3 };
  const { [select()]: x, y, ...rest } = source;
  console.log("computed-rest", keys, reads, x, y, JSON.stringify(rest));
}

interface ProjectionSource { item?: { value: number; extra: string }; extra: number }
interface ProjectionTarget { item?: { value: number } }
function projectFields(value: ProjectionSource): ProjectionTarget { return value; }
const absentProjection: ProjectionSource = { extra: 1 };
const fullProjection: ProjectionSource = { item: { value: 2, extra: "nested" }, extra: 3 };
const projectedAbsent = projectFields(absentProjection);
console.log("record-projection", "item" in projectedAbsent, projectedAbsent.item?.value, projectFields(fullProjection).item?.value);

function formatTag(tagLabel = "item", count = 1, suffix: string | null = null): string {
  return `${tagLabel}:${count}:${suffix ?? "none"}`;
}
function sumWithBase(start = 10, ...rest: number[]): number {
  return rest.reduce((acc, v) => acc + v, start);
}
function failNumber(): number {
  throw new Error("default evaluated");
}
let calls = 0;
const sparse: Array<number | undefined> = [undefined, 7];
const filled = sparse.map((v = ++calls, i = v + 10) => v + i);
const present: Array<number | undefined> = [1];
const unthrown = present.map((v = failNumber()) => v);
const fixedArgs: [string, number] = ["spread", 5];
console.log("defaults", formatTag(), formatTag(undefined, 5), formatTag("box", undefined, "kg"), formatTag("box", 2, null), sumWithBase(), sumWithBase(5, 1, 2, 3), formatTag(...fixedArgs), sumWithBase(undefined, ...[1, 2, 3]));
console.log("callback-defaults", calls, filled.join(","), unthrown[0]);

function stringifyUnknown(v: unknown): string {
  return JSON.stringify(v);
}
function extractId<T extends { id: string }>(item: T): string {
  return item.id;
}
type Kind = "a" | "b";
function assertNever(x: never): never {
  throw new Error("unexpected: " + String(x));
}
function classifyKind(k: Kind): number {
  if (k === "a") return 1;
  if (k === "b") return 2;
  const exhaustive: never = k;
  return assertNever(exhaustive);
}
const isBig = (x: { score: number }): boolean => x.score >= 20;
const scores = [{ score: 10 }, { score: 20 }, { score: 30 }];
console.log("functions", stringifyUnknown(JSON.parse('{"k":7}')), extractId({ id: "i1" }), classifyKind("a"), classifyKind("b"), scores.filter(isBig).length, isBig(scores[0]));

class Counter {
  static step = 2;
  static scaled(n: number): number {
    return n * Counter.step;
  }
  static from(n: number): Counter {
    return new Counter(n);
  }
  count: number;
  label = "ctr";
  constructor(initial = 0) {
    this.count = initial;
  }
  get value(): number {
    return this.count;
  }
  set value(v: number) {
    this.count = v;
  }
  inc(by = 1): number {
    this.count += by;
    return this.count;
  }
  describe(): string {
    return `${this.label}:${this.count}`;
  }
}
class BigCounter {
  count = 1n;
  get value() { return this.count; }
  set value(v: bigint) { this.count = v; }
}
const bigCounter = new BigCounter();
console.log("accessor update", String(++bigCounter["value"]), typeof bigCounter.count, String(bigCounter.value++));

class Holder<T> {
  item: T;
  constructor(item: T) {
    this.item = item;
  }
  unwrap(): T {
    return this.item;
  }
}
const counter = new Counter(5);
const before = `${counter.value}:${counter.inc(3)}:${counter.inc()}`;
counter.value = 12;
const incremented = ++counter.value;
const fromStatic = Counter.from(10);
fromStatic.inc(5);
const boxed = new Holder<string>("hello");
console.log("classes", before, incremented, counter.describe(), Counter.scaled(4), fromStatic.describe(), boxed.unwrap());
console.log("instanceof", counter instanceof Counter, counter instanceof Holder, boxed instanceof Holder, boxed instanceof Counter);

interface UpdateCell { value: number }
function updateReceiver(cell: UpdateCell, visits: number[]): UpdateCell { visits.push(1); return cell; }
function recordUpdates(x: number): number {
  const cell: UpdateCell = { value: x };
  const visits: number[] = [];
  const first = updateReceiver(cell, visits).value++;
  const second = --updateReceiver(cell, visits).value;
  return first * 100 + second * 10 + cell.value + visits.length * 1000;
}
console.log("record-updates", recordUpdates(3));

interface OptionalFields { label?: string; value?: number | null; next?: OptionalFields | null; }
function readOptionalFields(value: OptionalFields): number {
  let result = 0;
  if (value.label !== undefined) result += value.label.length;
  if (value.value === undefined) result += 10;
  else if (value.value === null) result += 20;
  else result += value.value;
  const next = value.next;
  if (next !== undefined && next !== null) result += readOptionalFields(next);
  return result;
}
function optionalClosedFields(n: number): number {
  const empty: OptionalFields = {};
  const nullable: OptionalFields = { value: null, next: { label: 'abc', value: n } };
  const parsed: OptionalFields = JSON.parse('{"value":null,"next":{"label":"é"}}');
  if (JSON.stringify(empty) !== '{}') return -1;
  if (JSON.stringify(parsed) !== '{"value":null,"next":{"label":"é"}}') return -2;
  empty.label = 'x';
  empty.value = 5;
  empty.label = undefined;
  empty.value = undefined;
  return readOptionalFields(empty) + readOptionalFields(nullable) + readOptionalFields(parsed);
}
console.log("optional-fields", optionalClosedFields(7));

function traceLiteral(value: number): number {
  console.log("literal-field", value);
  if (value < 0) throw new Error("negative");
  return value;
}
const orderedPoint: { x: number; y: number } = { y: traceLiteral(1), x: traceLiteral(2) };
console.log("literal-result", orderedPoint.x - orderedPoint.y);
function tracePoint(value: number): { x: number; y: number } {
  return { y: traceLiteral(value), x: traceLiteral(value + 1) };
}
const { x: discardedPoint, ...orderedRest } = {
  ...tracePoint(3), y: traceLiteral(5), x: traceLiteral(6), extra: traceLiteral(7)
};
console.log("construction-order", discardedPoint, JSON.stringify(orderedRest));
try {
  const failedPoint = { ...tracePoint(8), extra: traceLiteral(-1), ...tracePoint(100) };
  console.log("unreachable-point", failedPoint.x);
} catch {
  console.log("construction-stopped");
}

function indexById<T extends {id:string}>(rows:T[]):Map<string,T> {
  const result = new Map<string,T>();
  for(const row of rows) {
    if(result.has(row.id)) throw new Error("duplicate");
    result.set(row.id,row);
  }
  return result;
}
function defaultedValue<T>(value:T):T {
  const read = (fallback:T = [value].map((item:T):T => item)[0]):T => fallback;
  return read();
}
const indexedRow = {id:"a",count:defaultedValue(7)};
const genericIndex = indexById([indexedRow]);
indexedRow.count = 9;
console.log("generic-collection", indexById([{id:"a",name:defaultedValue("payload")}]).get("a")?.name,
  genericIndex.get("a") === indexedRow, genericIndex.get("a")?.count);
const emptyIndexedRows:{id:string,name:string}[] = [];
console.log("generic-empty", indexById(emptyIndexedRows).size);
try { indexById([indexedRow,indexedRow]); } catch(e) { console.log("generic-duplicate", e instanceof Error); }

const [messageLimit, ...remainingLimits] = [2, 4, 6];
function readExact<I extends string | number[], N extends number | undefined>(input: I, n: N) { return input.slice(0, n); }
function readMessage<I extends string | number[]>(input: I) { return readExact(input, messageLimit); }
function messageLength<M extends {length: number}>(message: M) { return message.length; }
function headLength<M extends string | number[]>(messages: M[]) { return messages[0].length; }
const textMessage = readMessage("abc");
const listMessage = readMessage([10, 20, 30]);
console.log("generic-results", messageLength(textMessage), messageLength(listMessage),
  headLength([readMessage("xyz")]), listMessage[1], remainingLimits.length);
function forwarded<T>(value: T) { return forwardTarget(value); }
function forwardTarget<U>(value: U): U { return value; }
const forwardedLocal = forwarded(2);
console.log("forwarded-local", forwardedLocal);

function spellSymbols(symbols: { key: string; spelling: string }[]): string[] {
  const byKey = new Map(symbols.map(symbol => [symbol.key, symbol] as const));
  const spellings: string[] = [];
  for (const [key, symbol] of byKey) {
    for (let suffix = symbol.spelling; suffix.length > 0; suffix = suffix.slice(1)) {
      spellings.push(key + "=" + suffix);
    }
  }
  return spellings;
}
console.log(JSON.stringify(spellSymbols([{ key: "x", spelling: "ab" }, { key: "y", spelling: "c" }])));

function revisions(keys: string[], saved: Map<string, string>): { prior: string | null; next: string }[] {
  return keys.map(key => ({ prior: saved.get(key) ?? null, next: key }));
}
console.log("nullable-history", JSON.stringify(revisions(["d", "e"], new Map([["d", "D"]]))));

function describeFields(record: any): string {
  let text = "";
  for (const key of Object.keys(record)) text += key + "=" + String(record[key]) + ";";
  return text;
}
console.log("mixed-record", describeFields({ name: "x", count: 2, flag: true, missing: null }));
function orderedFields(reverse: boolean) {
  return reverse ? { count: 1, name: "a" } : { name: "b", count: 2 };
}
for (const reverse of [true, false]) {
  const row = orderedFields(reverse);
  console.log("record-order", row.name, row.count, describeFields(row));
}
function pickField(flag: boolean): string {
  const value = { text: "hi", count: 4 }[flag ? "text" : "count"];
  return typeof value === "number" ? value.toFixed(1) : value.toUpperCase();
}
console.log("mixed-scalar-record", pickField(true), pickField(false));

// Object.assign reads each source property with its getter and writes it through the target's
// setter, as a spread reads but defines.
{
  const source: any = JSON.parse('{"a":1}');
  let reads = 0;
  Object.defineProperty(source, "b", { get() { reads++; return 2; }, enumerable: true });
  const spread: any = { ...source };
  const assigned = Object.assign(JSON.parse("{}"), source);
  const target: any = JSON.parse("{}");
  const written: number[] = [];
  Object.defineProperty(target, "x", { set(value: number) { written.push(value); }, get() { return 0; } });
  Object.assign(target, { x: 4 });
  console.log("assign-accessors", JSON.stringify(spread), JSON.stringify(assigned), reads, written.join(","),
    JSON.stringify(target), JSON.stringify(Object.entries(source)));
}

// A dynamic object key converts with its toString on reads, writes, `in`, Object.hasOwn and
// delete.
{
  const key: any = JSON.parse("{}");
  key.toString = () => "k";
  const target: any = JSON.parse("{}");
  target[key] = 5;
  const found = [target[key], target.k, key in target, Object.hasOwn(target, key)];
  delete target[key];
  console.log("object-key", JSON.stringify(found), JSON.stringify(target));
}

// A computed key in an object literal, a class method or a class field converts with its
// toString.
const computedKey: any = JSON.parse("{}");
computedKey.toString = () => "k";
class ComputedMethod {
  [computedKey]() {
    return 2;
  }
}
class ComputedField {
  [computedKey] = 3;
}
{
  const literal: any = { [computedKey]: 1 };
  const method: any = new ComputedMethod();
  console.log("computed-key", JSON.stringify(literal), method.k(), JSON.stringify(new ComputedField()));
}

// Function values: `call` and `apply` with a receiver, array spreads into rest parameters, and
// identity: each evaluation of a closure is a new function.
type Forwarded = (...args: unknown[]) => unknown;
class CallbackHolder {
  callback!: Forwarded;
}
const forwardedLog: string[] = [];
let forwardedBase = 10;
function hold<F extends Forwarded>(callback: F): CallbackHolder {
  const holder = new CallbackHolder();
  holder.callback = callback;
  return holder;
}
const holders = [
  hold((...args: unknown[]) => { forwardedLog.push(`rest ${JSON.stringify(args)}`); }),
  hold((a, b) => { forwardedLog.push(`fixed ${a} ${b}`); }),
  hold((a, ...more: unknown[]) => { forwardedLog.push(`mixed ${a} ${JSON.stringify(more)} ${forwardedBase}`); }),
  hold(function (this: unknown, ...args: unknown[]) { forwardedLog.push(`this ${JSON.stringify(this)} ${args.length}`); }),
];
forwardedBase = 11;
const forwardedReceiver = { r: 1 };
for (const holder of holders) {
  holder.callback.apply(forwardedReceiver, [1, 2, 3]);
  holder.callback.call(forwardedReceiver, 7, ...[8, 9]);
}
console.log(forwardedLog.join("\n"));
const sharedFunction = () => 1;
function sameFunction<F>(a: F, b: F): boolean {
  return a === b;
}
function localFunction(): boolean {
  const f = () => 2;
  return sameFunction(f, f);
}
function freshFunction() {
  return () => 3;
}
console.log("identity", sameFunction(sharedFunction, sharedFunction), localFunction(),
  sameFunction(freshFunction(), freshFunction()));

// A dictionary, field or static field annotated with a function type holds the functions that
// code writes into it, a function written into a dynamic object stays callable, and a parameter
// with a function type takes either of the closures a function returns.
const fnHandlers: Record<string, (x: number) => number> = {};
fnHandlers.double = (x) => x * 2;
fnHandlers["inc"] = (x) => x + 1;
class FnBus {
  handlers: (() => number)[] = [];
  nested: { g: () => number } = { g: () => 7 };
  on(h: () => number) { this.handlers.push(h); }
  fire(): number { let t = 0; for (const h of this.handlers) t += h(); return t; }
}
class FnStatics {
  static count = 0;
  static k = 3;
  static inc = () => ++FnStatics.count;
  static make = (n: number) => n * FnStatics.k;
}
function storeFunction(target: any, key: string, f: (x: number) => number) { target[key] = f; return f(2); }
function scaled(next: (x: number) => number[], k: number) { return (x: number) => next(x * k); }
{
  const bus = new FnBus();
  const idle = new FnBus();
  bus.on(() => 1);
  bus.on(() => 2);
  const target: any = {};
  const stored = storeFunction(target, "a", (x) => x * 4);
  FnStatics.inc();
  FnStatics.inc();
  const make = FnStatics.make;
  console.log("function-containers", fnHandlers.double(3), fnHandlers.inc(3), Object.keys(fnHandlers).join(),
    bus.fire() + idle.fire(), bus.nested.g(), stored, target.a(3), FnStatics.count, make(3),
    [1, 2].map(FnStatics.make).join("-"), FnStatics.make.name, typeof FnStatics.inc,
    scaled(scaled((x) => [x], 2), 3)(1).join());
}

{
  // A static that no class of the heritage defines is the built-in constructor's, and another
  // constructor than the built-in makes the result of `from` and `of`, as `new` does, before
  // the values are read. A class's parent value is checked as ClassDefinitionEvaluation does.
  // The methods, getters and setters of an object literal are no constructors.
  class Bytes extends Uint8Array {}
  class List extends Array<number> {}
  const order: string[] = [];
  class Logged extends Array<string> {
    constructor(...items: any[]) {
      order.push("new:" + items.length);
      super(...items);
    }
  }
  const mapped = Logged.from({ length: 2, 0: "a", 1: "b" }, (value: string) => {
    order.push("map:" + value);
    return value;
  });
  const listed = List.from(new Set([5, 6]));
  const bytes = Bytes.of(7, 8);
  const plain: any = (Array.from as any).call(() => 1, [4]);
  let count = 1;
  const literal: any = {
    m() { return count; },
    h() { return 4; },
    get g() { return 2; },
    set s(value: number) { count = value; },
    f: function () { return 3; },
  };
  const functions = [literal.m, literal.h, Object.getOwnPropertyDescriptor(literal, "g")!.get,
    Object.getOwnPropertyDescriptor(literal, "s")!.set, literal.f];
  const constructs = functions.map((f: any) => {
    try {
      return typeof new f();
    } catch (error) {
      return (error as Error).name + ":" + typeof f.prototype;
    }
  });
  const parents: string[] = [];
  const Odd: any = function () {};
  Odd.prototype = 3;
  for (const value of [5, undefined, {}, null, Odd] as any[]) {
    try {
      const Made = class extends value {};
      parents.push(String(Object.getPrototypeOf(Made.prototype)));
    } catch (error) {
      parents.push((error as Error).message);
    }
  }
  console.log("inherited-statics", listed.join(), listed instanceof List, bytes.join(), bytes instanceof Bytes,
    mapped instanceof Logged, mapped.join(), order.join(), Array.isArray(plain) && !(plain instanceof Logged),
    parents.join("|"), constructs.join());
}
{
  // `Array.from` on a subclass defines each element before it reads the next and closes the
  // iterator when a definition fails. `%TypedArray%.from` tests its receiver before it reads
  // the source, and `of` tests a derived byte view by its own length. Each reads the iterator
  // method of a missing source, which throws Node's TypeError.
  const t = (f: () => unknown) => { try { return String(f()); } catch (e) { return (e as Error).name; } };
  const said = (f: () => unknown) => { try { return String(f()); } catch (e) { return (e as Error).message; } };
  let made: any;
  class Collected extends Array<number> { constructor(...args: any[]) { super(...args); made = this; } }
  let seen = "";
  const collected = Collected.from([5, 6], (v: number, k: number) => { if (k === 1) seen += made[0]; return v; });
  class Fixed extends Array<number> { constructor() { super(); Object.preventExtensions(this); } }
  let closed = "";
  function* pair() { try { yield 7; yield 8; } finally { closed += "c"; } }
  let sourceReads = 0;
  const source = { get length() { sourceReads++; return 1; }, 0: 7 };
  class Short extends Uint8Array { constructor(n: number) { super(0); Object.defineProperty(this, "length", { value: n + 100 }); } }
  console.log("constructed-from", seen + ":" + collected.join(), t(() => Fixed.from(pair())) + closed,
    t(() => Reflect.apply(Uint8Array.from, () => 0, [source])) + sourceReads, t(() => Short.of(8)));
  const ArrayValue: any = Array;
  console.log("from-missing", said(() => Collected.from(null as any)), said(() => ArrayValue.from(undefined)),
    said(() => Short.from(null as any)), said(() => Uint8Array.from(undefined as any)));
}
{
  const ring: any = { v: 1, next: undefined };
  const other: any = { v: 2, next: undefined };
  ring.next = other;
  other.next = ring;
  const self = { v: 1, next: null as any };
  self.next = self;
  self.v = 5;
  const parsed: any = { next: undefined, prev: null };
  parsed.next = JSON.parse("1");
  parsed.prev = JSON.parse('"p"');
  console.log("vacant-fields", ring.next.next.v, ring.next.next === ring, self.next.v, parsed.next, parsed.prev);
}
{
  interface Point { x: number }
  const wide = { x: 1, label: "wide" };
  const points: Point[] = [wide];
  const pair: [Point, number] = [wide, 2];
  const named: Record<string, Point> = {};
  named.a = wide;
  const byName = new Map<string, Point>([["a", wide]]);
  points[0].x = 3;
  const kept: Point[] = [pair[0], named.a, byName.get("a")!, { point: wide }.point];
  console.log("stored-objects", kept.every((point) => point === wide && point.x === 3), JSON.stringify(points), JSON.stringify(named));
}
{
  type Shared = { a: number };
  type SharedPair = [Shared, number];
  type ByName<V> = Map<string, V>;
  type SharedRows<V> = ByName<V[]>;
  const gone = (row: Shared | undefined) => row === undefined ? "gone" : String(row.a);
  const put = (map: Map<string, Shared | undefined>, key: string) => { map.set(key, undefined); };
  const make = (): Map<string, Shared> => new Map<string, Shared>([["x", { a: 1 }]]);
  const empty = (): ByName<number> => new Map();
  const table = make(), counts = empty(), wide: Map<string, number | undefined> = counts;
  put(table, "x"); put(table, "y"); wide.set("n", undefined);
  const names = new Set<string>(["b"]);
  ((view: Set<string | null>) => { view.add(null); })(names);
  const twins = (): SharedPair => [{ a: 1 }, 2];
  const pair = twins(), kept: SharedPair = [{ a: 5 }, 6], loose: [Shared | undefined, number | undefined] = pair;
  loose[0] = undefined; loose[1] = undefined;
  const grouped: SharedRows<Shared> = new Map();
  const add = <T>(rows: SharedRows<T>, key: string, item: T) => { rows.set(key, [...(rows.get(key) ?? []), item]); return rows.get(key)!.length; };
  console.log("shared-entries", [...table].map(([key, row]) => key + gone(row)).join(), [...counts.values()].map(String).join(),
    [...names].map(String).join(), gone(pair[0]), String(pair[1]), gone(kept[0]), add(grouped, "k", { a: 1 }), add(grouped, "k", { a: 2 }));
}

{
  interface Branch { note: string; up: Branch | null; k: number }
  interface Link { n: number; next?: Link }
  const clear = (view: { note: string | undefined }) => { view.note = undefined; };
  const rename = (view: { note: string }) => { view.note += "!"; };
  const root: Branch = { note: "root", up: null, k: 1 }, leaf: Branch = { note: "leaf", up: root, k: 2 };
  rename(leaf); clear(root); rename(leaf);
  const zero = (view: { n: number | undefined }) => { view.n = undefined; };
  const chain: Link = { n: 1, next: { n: 2, next: { n: 3 } } };
  zero(chain.next!);
  let total = "";
  for (let at: Link | undefined = chain; at; at = at.next) total += String(at.n) + ";";
  const list: Link[] = [{ n: 1 }, { n: 2 }];
  zero(list[0]!);
  console.log("shared-fields", String(leaf.up!.note), leaf.note, leaf.k, total, JSON.stringify(list));
}

{
  interface Bud { tag: "bud"; v: number; note: string }
  interface Stem { tag: "stem"; w: number; note: string; next: Plant | null }
  type Plant = Stem | Bud;
  const clear = (view: { note: string | undefined }) => { view.note = undefined; };
  const rename = (view: { note: string }) => { view.note += "!"; };
  const show = (plant: Plant | null): string => plant === null ? "null"
    : plant.tag === "bud" ? plant.v + String(plant.note) : plant.w + String(plant.note) + show(plant.next);
  const bud: Bud = { tag: "bud", v: 4, note: "b" }, stem: Stem = { tag: "stem", w: 2, note: "s", next: bud };
  const plants: Plant[] = [bud, { tag: "stem", w: 1, note: "t", next: stem }], box: { plant: Plant } = { plant: bud };
  let held: Plant = bud, maybe: Plant | null = null, only: Bud = { tag: "bud", v: 9, note: "o" };
  const before = show(held) + show(maybe) + show(only);
  rename(plants[0]!); clear(bud); rename(plants[1]!);
  const between = show(held);
  held = stem; maybe = bud; only = bud;
  clear(held);
  console.log("shared-arms", before, between, plants.map(show).join(), show(box.plant), show(held), show(maybe), show(only),
    held === stem, only === bud, plants[0] === box.plant);
}

{
  type Step = (n: number) => number;
  interface Stage { run: Step; n: number; next?: Stage }
  const first: Step = n => n + 7, second: Step = n => n + 8;
  const stage: { run: Step; n: number } = { run: n => n + 1, n: 1 };
  let current: { run: Step; n: number } = stage;
  const seen = [current.run(1)];
  const swap = (step: Step) => { current = { run: step, n: 2 }; };
  swap(first); seen.push(current.run(1)); swap(second); seen.push(current.run(1));
  current = stage; current.n = 6; current.run = second;
  seen.push(stage.run(1), stage.n);
  let chain: Stage = { run: first, n: 1 };
  chain = { run: second, n: 2, next: chain };
  let steps: [Step, Step] = [first, second];
  steps = [second, first];
  let table: Record<string, Step> = { a: first };
  table = { a: second, b: n => n + 3 };
  console.log("function-slots", seen.join(), current === stage, chain.run(1), chain.next!.run(1), steps.map(step => step(1)).join(), table.a!(1), table["b"]!(1));
}

{
  const reader = 3 as any as ReadableStreamDefaultReader;
  let failure = "none";
  try { reader.read(); } catch (error) { failure = String(error instanceof TypeError); }
  console.log("wrong-reader", typeof reader, failure);
}

{
  const inferred: any = { a: 1, b: 2 }, renamed: any = {};
  for (const name of ["c", "a"]) renamed[name] = name;
  console.log("inferred-slots", JSON.stringify(Object.assign(inferred, renamed)), inferred.a);
  const counted = { a: 1 }, row = [1, 2];
  counted.a = JSON.parse('"x"');
  row[0] = JSON.parse('"y"');
  console.log("inferred-writes", counted.a, row[0]);
}

{
  class Meter { v = 3; get twice() { return this.v * 2; } read() { return "m" + this.v; } }
  const typed: { x: Meter } = { x: new Meter() }, loose: { x: any } = { x: 1 };
  const both: { x: any }[] = [typed, loose];
  const settle = (q: any) => { const read = q(); q = 0; return read + q; };
  console.log("outgrown-slots", both[0]!.x.read(), typed.x.twice, typed.x.read(), settle(() => "ok"));
}

{
  const absent: { x?: number } = {}, unknown: { x?: any } = {}, removed: any = { x: 1, y: 2 };
  delete removed.x;
  for (const heir of [absent, unknown, removed]) Object.setPrototypeOf(heir, { x: 5 });
  const size = (x: number | string | { n: number }) => typeof x === "object" ? x.n : x;
  const wrap = (x: any, n: number): any => n <= 0 ? x : wrap([x], n - 1);
  const grow = <T>(value: T, n: number): number => n === 0 ? 0 : 1 + grow([value], n - 1);
  const cell = { n: 1 };
  function* cells(): Generator<{ n: number }> { yield cell; yield cell; }
  for (const found of cells()) found.n++;
  const full = { x: new Map([["k", 1]]) }, empty = { x: null as any };
  const pick = (n: number): { x: any } => n ? full : empty;
  const filled = [1, 2, 3];
  filled.fill({ tag: "v" } as any, 1);
  const key = Symbol("key"), keyed: Record<symbol | string, any> = {};
  keyed[key] = 1;
  const rows: Array<[number, string]> = [];
  const push = (to: Array<[number, string]>) => { to.push([3, "b"]); };
  push(rows);
  console.log("found-values", absent.x, unknown.x, removed.x, [1, "a", { n: 4 }].map(size).join(), JSON.stringify(wrap({ a: 1 }, 3)),
    grow(1, 20), cell.n, typeof pick(1).x.set, pick(0).x, JSON.stringify(filled), keyed[key], rows[0]![0] * 2);
}

{
  type Entry = { name: string; tags: string[]; size?: number };
  const partial = { name: "a" };
  const entries: Entry[] = [partial as Entry];
  const held: { entry: Entry } = { entry: { name: "b" } as Entry };
  const before = [entries[0].size, held.entry.tags].map(String).join();
  held.entry.tags = ["x"];
  console.log("lacking-members", before, held.entry.size ?? "none", held.entry.tags.length);
}

{
  let calls = "";
  const two = () => ({ valueOf() { calls += "v"; return 2; } });
  const cell: any = { y: 1 }, row: any[] = [1, "x"];
  cell.y = two();
  row[0] = two();
  const caught = (value: any) => { try { throw value; } catch (error: any) { return `${error + error},${typeof -error}`; } };
  console.log("converted-objects", cell.y + 1, cell.y > 1, -cell.y, row[0] + 1, row[0] < row[1], caught(two()), caught("a"), caught(2n), calls);
}

{
  type Scopes = Scope[];
  interface Scope { name: string; outer: Scopes; seen: Seen }
  type Seen = Record<string, Scope>;
  interface Counts { [key: string]: number }
  const scope = (name: string): Scope => ({ name, outer: [], seen: {} });
  const root = scope("root"), stack = [root], seen: { [key: string]: Scope } = { root };
  root.outer = stack;
  root.seen = seen;
  stack.push(scope("leaf"));
  seen.leaf = stack[1]!;
  const wide: Counts = { a: 1 }, plain: Record<string, number> = { b: 2 };
  const all: Counts[] = [plain], entries = new Map([["wide", wide], ["plain", plain]]);
  all.push(wide, plain);
  plain.b = 3;
  console.log("named-slots", root.outer.length, root.outer[1]!.name, Object.keys(root.seen).join(), root.seen.leaf === stack[1],
    all[2]!.b, entries.get("plain")!.b, Object.keys(all.length > 2 ? wide : plain).join());
}

{
  interface Finding { span?: { end: number } }
  interface Report { ok: boolean; findings: Finding[] }
  interface Analysis extends Report { warnings: Finding[] }
  class Failure extends Error { readonly span: { end: number }; constructor(m: string, s: { end: number }) { super(m); this.span = s } }
  const failure = (e: unknown): Failure | null => e instanceof Failure ? e : null
  const toFinding = (e: unknown): Finding | null => { const f = failure(e); if (!f) return null; return { span: f.span } }
  const check = (e: unknown): Report => { try { throw e } catch (x) { const f = toFinding(x); if (f) return { ok: false, findings: [f] }; throw x } }
  const warn = (item: { span: { end: number } }): Finding | null => ({ span: item.span })
  const collect = (all: { span: { end: number } }[]): Finding[] => { const out: Finding[] = []; for (const f of [warn(all[0]!)]) if (f) out.push(f); return out }
  const analyze = (e: unknown, items: { span: { end: number } }[]): Analysis => {
    const c = check(e)
    if (!c.ok) return { ...c, warnings: [] }
    const warnings = collect(items)
    return { ok: true, findings: warnings, warnings }
  }
  const rejected = analyze(new Failure("l", { end: 3 }), [{ span: { end: 2 } }])
  rejected.warnings.push({ span: { end: 4 } })
  console.log("rethrown-report", JSON.stringify(rejected), rejected.findings.length)
}

{
  interface Tree<T> { value: T; kids: Tree<T>[] }
  interface Nest<T> { value: T; next: Nest<T[]> | null }
  class Box<T> { value: T; constructor(value: T) { this.value = value; } }
  const depth = <T>(tree: Tree<T>): number => tree.kids.reduce((most, kid) => Math.max(most, depth(kid)), 0) + 1;
  const open = <T>(box: Box<T>): T => box.value;
  const values = <V>(entries: Record<string, V>): V[] => Object.keys(entries).map(key => entries[key]!);
  const tree: Tree<number> = { value: 1, kids: [{ value: 2, kids: [] }] };
  tree.kids.push({ value: 3, kids: [tree.kids[0]!] });
  const nest: Nest<number> = { value: 1, next: { value: [2], next: { value: [[3]], next: null } } };
  console.log("generic-records", depth(tree), depth({ value: "leaf", kids: [] }), open(new Box(3)) + 1, open(new Box("b")),
    values({ a: 1, b: 2 }).join(), nest.value, nest.next!.value[0], nest.next!.next!.value[0]![0]);
}

{
  interface Bag { v: any; n: number }
  const made = (v: any): Bag => ({ v, n: 2 });
  const bags: Bag[] = JSON.parse('[{"v":[1,2],"n":3},{"v":"s","n":4}]');
  const bag = made(1);
  bag.v = "x";
  bags.push(bag, { v: { q: 1 }, n: 5 });
  console.log("any-fields", JSON.stringify(bags), made(2).v + 1, bags[0]!.v.length);
}

{
  const sum = (values: Iterable<number>) => {
    let total = 0;
    for (const value of values) total += value;
    return total;
  };
  const custom: any = { [Symbol.iterator]: () => [5, 6].values() };
  class Held {
    view: Iterable<number>;
    constructor(view: Iterable<number>) {
      this.view = view;
    }
  }
  const pick = (own: boolean): Iterable<number> => (own ? custom : [1, 2]);
  let slot: Iterable<number> = custom;
  const first = sum(slot);
  slot = [3, 4];
  console.log("iterable-slots", first, sum(slot), sum(pick(true)), sum(pick(false)), sum(new Held(custom).view), sum(new Held([7]).view));
}

{
  class Entry {
    parts = new Map<bigint, Date>();
    limit: number = 1;
  }
  const entries = new Map<number, Entry>();
  const entryAt = (id: number): Entry => {
    const entry = entries.get(id);
    if (entry === undefined) throw new Error("no entry");
    return entry;
  };
  class Settings {
    timeout: number;
    constructor(options: any) {
      this.timeout = options.timeout;
    }
  }
  const reasons = [];
  try {
    reasons.push(entryAt(1).limit);
  } catch (error) {
    reasons.push((error as Error).message);
  }
  const given: any[] = [{ timeout: 5 }, {}, { timeout: [1, 2] }];
  for (const options of given) reasons.push(typeof new Settings(options).timeout);
  console.log("class-fields", entries.size, reasons.join());
}

{
  interface Labeled<T> extends Array<T> {
    label?: string;
  }
  type Nested = number | Labeled<Nested>;
  const depth = (value: Nested): number =>
    typeof value === "number" ? 0 : 1 + Math.max(0, ...value.map(depth));
  type Settings = null | Partial<{ limit: number; inherited: Settings }>;
  const limit = (settings: Settings): number =>
    settings === null ? 0 : settings.limit ?? limit(settings.inherited ?? null);
  console.log("aliases-without-slots", depth([1, [2, [3]]]), limit({ inherited: { limit: 4 } }));
}

{
  const twice = <T>(value: T) => ({ left: value, right: value });
  const deeper = <T>(value: T) => twice(twice(twice(twice(value))));
  const shared = deeper(deeper(deeper(deeper(deeper(deeper({ leaf: 1 }))))));
  const middle = shared.left.right.left.right;
  console.log("shared-parts", shared.left === shared.right, middle === shared.right.left.right.left);
}

{
  class Box {
    held: symbol | null;
    constructor() { this.held = Symbol("held"); }
    drop() { this.held = null; }
  }
  const told = (value: unknown) => (value === null ? "null" : typeof value);
  const box = new Box(), before = told(box.held);
  box.drop();
  console.log("cleared-field", before, told(box.held));
}

{
  interface Entry { at?: Date; failure: Error | null; count: number }
  const entry = (count: number): Entry =>
    count > 5 ? { failure: null, count } : { at: new Date(count), failure: new RangeError("e" + count), count };
  for (const source of [entry(1), entry(6)]) {
    const copy = { ...source, count: 0 }, { count, ...rest } = source;
    console.log("copied-builtins", copy.at === source.at, copy.failure === source.failure, copy.count, count,
      rest.at?.getTime(), rest.failure?.name, Object.keys(rest).join());
  }
}

{
  class Settings { static depth = 4; static label = () => "deep"; }
  const twice = Object.assign((n: number) => n * 2, { unit: "px" });
  const { depth, ...others } = Settings;
  const copied = { ...Settings }, { ...plain } = (n: number) => n;
  const { message, ...failure } = Object.assign(new Error("lost"), { code: 7 });
  console.log("copied-functions", copied.depth, copied.label(), depth, others.label(), { ...twice }.unit,
    Object.keys(plain).length, message, JSON.stringify(failure));
}

{
  const pick = (flag: number): { a: string; c: number } | { a: boolean; d: string } | undefined =>
    flag === 0 ? undefined : flag === 1 ? { a: "x", c: 1 } : { a: true, d: "d" };
  const entries: Record<string, string> = { b: "y" };
  const list: any[] = [{ a: null }];
  const target = { a: 1, b: 2 };
  const seen: string[] = [];
  for (const flag of [0, 1, 2]) {
    Object.assign(target, structuredClone(pick(flag)));
    seen.push(JSON.stringify({ ...target, ...pick(flag) }));
  }
  Object.assign(target, structuredClone(entries), structuredClone(list)[0]);
  console.log("copied-fields", seen.join(), JSON.stringify(target), target.b);
}

{
  const early = [1].length === 1;
  const options = early ? undefined : { silent: true };
  const own = { ...options };
  console.log("copied-nothing", JSON.stringify(own), JSON.stringify({ silent: false, depth: 1, ...own }), own.silent);
}

{
  const held = { code: 1, text: "x" };
  const options: ErrorOptions = {};
  options.cause = held;
  const failure = new Error("failed", options);
  delete (failure.cause as { text?: string }).text;
  const inherited = new TypeError("failed", Object.create({ cause: 5 }));
  console.log("held-causes", failure.cause === held, JSON.stringify(held), held.text, inherited.cause);
}

{
  const make = () => ({ text: "kept" as string | null, list: [1] as any[] });
  const inherited = (x: any) => { const child: any = {}; Object.setPrototypeOf(child, { x }); return child.x; };
  const assigned = (x: any) => {
    const holder: any = Object.defineProperty({}, "write", { set(value: any) { this.x = value; } });
    holder.write = x;
    return { ...holder }.x;
  };
  const collected = (x: any) => [...new Map([["key", x]]).values()][0];
  const yielded = (x: any) => { function* once() { yield x; } return once().next().value; };
  const retained = (x: any) => { const bag: any = JSON.parse("{}"); bag.x = x; return Object.assign({}, bag).x; };
  const a = make(), b = make(), c = make(), d = make(), e = make();
  for (const reached of [inherited(a), assigned(b), collected(c), yielded(d), retained(e)]) {
    reached.text = null;
    reached.list.push("added");
  }
  console.log("reached-objects", [a, b, c, d, e].map(({ text, list }) => `${text} ${list.join()}`).join());
}

{
  const parsed: any = JSON.parse("{}"), list = [1], counted = { count: 1 }, holder: any = { count: 1 };
  let kept: any;
  const keeper: any = { keep(target: any, value: any) { kept = target; target.saved = value; } };
  if (parsed.visit) parsed.visit(keeper);
  const pass = (receiver: any, target: any, value: any) => { receiver.keep(target, value); };
  const lose = (target: any, value: any) => pass(parsed.visit ? parsed.visit() : keeper, target, value);
  lose(holder, list);
  ({ ...holder }).saved.push("added");
  lose(counted, null);
  Object.defineProperty(kept, "count", { get: () => 7 });
  console.log("lost-callees", counted.count, list.join(), Object.keys(counted).join());
}
