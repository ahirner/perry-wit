const key: symbol = Symbol("field");
const other: symbol = Symbol("field");
const registered: symbol = Symbol.for("field");
console.log(typeof key, key.description, Symbol().description, Symbol.keyFor(key));
console.log(registered === Symbol.for("field"), Symbol.keyFor(registered));
console.log(key === other, key === registered, Symbol.iterator === Symbol.for("Symbol.iterator"));

const ancestor = Object.create(null);
ancestor[key] = 7;
ancestor.name = "ancestor";
const child = Object.create(ancestor);
console.log(child[key], child.name, Object.getPrototypeOf(child) === ancestor);
child[key] = 9;
child[other] = 11;
child[registered] = 13;
child["10"] = "ten";
child.name = undefined;
child["2"] = "two";
console.log(Object.keys(child).join(","), Object.hasOwn(child, "name"), child.name);
const symbols = Object.getOwnPropertySymbols(child);
console.log(symbols.length, symbols[0] === key, symbols[1] === other, symbols[2] === registered);
console.log(key in child, Object.hasOwn(child, key), delete child[key], child[key], Object.hasOwn(child, key));
const replacement = Object.create(null);
replacement[key] = 19;
console.log(Object.setPrototypeOf(child, replacement) === child, child[key], ancestor[key]);
try { Object.setPrototypeOf(replacement, child); } catch (error) { console.log(error instanceof TypeError); }
console.log(Object.getPrototypeOf(replacement) === null);

function makeCallable(n: number) {
    function schema(x: number) { return x + 1; }
    const alias = Object.setPrototypeOf(schema, ancestor);
    alias[key] = n;
    const reference: any = schema;
    console.log(schema === alias, reference[key]);
    return alias;
}
const first = makeCallable(1);
const second = makeCallable(2);
console.log(typeof first, first(41), first[key], second[key], first === second);
console.log(Object.getPrototypeOf(first) === ancestor);

const base = { value: 40 };
const derived = Object.create(base);
base.value = 41;
console.log(derived.value, Object.getPrototypeOf(derived) === base);
function increment(x: number) { return x + 1; }
const named = Object.setPrototypeOf(increment, base);
named[key] = 2;
console.log(increment(41), named.value, named[key]);
console.log(Object.hasOwn(named, key), delete named[key], Object.hasOwn(named, key));

const source = Object.create(ancestor);
ancestor.inheritedLabel = "inherited";
source[key] = 3;
source.label = "before";
function updateSource() {
    source.label = "after";
    return { value: 17 };
}
const copied = Object.assign(named, source, updateSource());
console.log(copied === named, named[key], named.label, named.value, Object.hasOwn(named, "inheritedLabel"));

function describe(value: number | null | undefined) { return Symbol(value as any).description; }
console.log(describe(0), describe(null), describe(undefined));

const methodBrand = "methodBrand";
const methods = {
    [methodBrand]: true,
    get answer() { return this.rebuild(1); },
    annotate(x: number) { return this.rebuild(x); },
    rebuild(x: number) { return x + 1; },
};
function makeSchema() {
    function schema() {}
    return Object.setPrototypeOf(schema, methods);
}
const schema = makeSchema();
console.log(schema.annotate(41));
function changeMethod(offset: number) {
    const override = { rebuild(x: number) { return x + offset; } };
    Object.setPrototypeOf(override, methods);
    Object.setPrototypeOf(schema, override);
}
changeMethod(5);
console.log(schema.annotate(41), typeof schema.rebuild, schema.answer, schema[methodBrand]);
schema.rebuild = undefined;
let argumentsEvaluated = 0;
try {
    schema.rebuild(++argumentsEvaluated);
} catch (error) {
    console.log(error instanceof TypeError, argumentsEvaluated);
}

const Item: any = function(this: any, value: number) { this[key] = value; };
const initial = { read(): number { return (this as any)[key]; } };
const updated = { read(): number { return (this as any)[key] + 1; } };
Item.prototype = initial;
const originalItem = new Item(41);
function replacePrototype() {
    Item.prototype = updated;
    return 41;
}
const updatedItem = new Item(replacePrototype());
console.log(originalItem.read(), updatedItem.read(), Object.getPrototypeOf(originalItem) === initial,
    Object.getPrototypeOf(updatedItem) === updated, Object.keys(Item).length);

class CachedItem {
    value: number;
    constructor(value: number) { this.value = value; }
    read() { return this.value; }
}
const itemCache = new WeakMap<object, CachedItem>();
function cachedItem(key: object) {
    const cached = itemCache.get(key);
    if (cached !== undefined) return cached;
    const fresh = new CachedItem(41);
    itemCache.set(key, fresh);
    return fresh;
}
const cacheKey = { id: 1 };
const firstItem = cachedItem(cacheKey);
firstItem.value++;
console.log(cachedItem(cacheKey).read(), cachedItem(cacheKey) === firstItem);

class CounterBase {
    value = 40;
    get nextValue() { return this.currentValue() + 1; }
    currentValue() { return this.value; }
}
class CounterChild extends CounterBase {
    currentValue() { return this.value + 1; }
}
const methodKey = Symbol("method");
const fieldKey = Symbol("value");
class ComputedCounter extends CounterBase {
    [methodKey](increment: number) { return this.value + increment; }
    get [fieldKey]() { return this.value; }
    set [fieldKey](value: number) { this.value = value; }
    static [methodKey](value: number) { return value * 2; }
}
const computed: any = new ComputedCounter();
computed[fieldKey] = 6;
console.log(computed[methodKey](4), computed[fieldKey], computed.value, ComputedCounter[methodKey](5));
const holder = Object.create(null);
holder.entry = new CounterChild();
const cloned = Object.assign(Object.create(Object.getPrototypeOf(holder.entry)), holder.entry);
console.log(holder.entry.currentValue(), holder.entry.nextValue, cloned.currentValue(), cloned.nextValue);
console.log(Object.getPrototypeOf(holder.entry) === Object.getPrototypeOf(cloned), Object.keys(Object.getPrototypeOf(holder.entry)).length);

let parserCalls = 0;
function makeParser() {
    parserCalls++;
    return (value: number) => value + 1;
}
class LazyEntry {
    get parser() { return (this as any).cachedParser ??= makeParser(); }
}
const lazy = new LazyEntry();
console.log(Object.keys(lazy).length, lazy.parser(41), lazy.parser(2), parserCalls, Object.keys(lazy).join(","));

const items = [1, 2];
holder.items = items;
for (const item of holder.items) {
    console.log(item);
    if (item === 1) items.push(3);
}
holder.items = "a🙂";
for (const item of holder.items) console.log(item);

function maybeParser(n: number) {
    return n ? (value: number) => value + n : 42;
}
const callableOrValue = maybeParser(3);
const numberOrCallable = maybeParser(0);
console.log(typeof callableOrValue, typeof numberOrCallable, numberOrCallable);
if (typeof callableOrValue === "function") console.log(callableOrValue(5));
try {
    (numberOrCallable as (value: number) => number)(1);
} catch (error) {
    console.log(error instanceof TypeError);
}

holder.callable = first;
console.log(typeof holder.callable, holder.callable[key], key in holder.callable,
    Object.hasOwn(holder.callable, key), Object.getPrototypeOf(holder.callable) === ancestor);

const callbackCache = new WeakMap<object, (value: number) => number>();
function cachedCallback(key: object, offset: number) {
    let callback = callbackCache.get(key);
    if (callback) return callback;
    callback = offset > 0 ? (x: number) => x + offset : (x: number) => x - 1;
    callbackCache.set(key, callback);
    return callback;
}
const otherKey = { id: 2 };
console.log(cachedCallback(cacheKey, 2)(40), cachedCallback(cacheKey, 10)(40), cachedCallback(otherKey, 0)(40));

const twoArguments = function(arity: number, body: any) {
    return function(a: any, b: any) { return body(a, b); };
};
holder.add = twoArguments(2, (a: number, b: number) => a + b);
holder.subtract = twoArguments(2, (a: number, b: number) => a - b);
console.log(holder.add(5, 3), holder.subtract(5, 3));

const makeClosure = () => () => 1;
const closure = makeClosure();
const closures = [];
for (let i = 0; i < 2; i++) closures.push(() => 1);
console.log(closure === closure, closure === makeClosure(), closures[0] === closures[1]);

function* nestedGenerator(n:number) { yield n; return n + 1; }
function* delegatingGenerator(n:number) { const result = yield* nestedGenerator(n); return result + 1; }
const delegated = delegatingGenerator(5);
console.log(delegated.next().value, delegated.next().value, delegated.next().done);

holder.make = () => new CounterChild();
const instance = holder.make();
console.log(instance instanceof CounterChild, instance instanceof CounterBase);
const parsedItems: any = JSON.parse('[{"k":1},{"k":2}]');
const detached = parsedItems[0];
delete parsedItems[0];
console.log(JSON.stringify(detached));
const indexed: any = JSON.parse('[1,2]');
const indexKey: any = "1";
indexed[indexKey] = 5;
console.log(JSON.stringify(indexed));
let widened: any = 0;
for (let i = 0; i < 3; i++) widened = { a: i, b: widened };
console.log(JSON.stringify(widened));
let reset: any[] = [];
for (let round = 0; round < 3; round++) {
  reset.push({ round });
  if (round === 1) reset = [];
}
console.log(JSON.stringify(reset));

class Bytes extends Uint8Array {
  constructor(size: number) {
    super(size);
  }
  static pair(first: number, second: number): Bytes {
    const bytes = new Bytes(2);
    bytes[0] = first;
    bytes[1] = second;
    return bytes;
  }
  total(): number {
    let sum = 0;
    for (let i = 0; i < this.length; i++) sum += this[i];
    return sum;
  }
}
const pair = Bytes.pair(3, 4);
pair[1] = 300;
console.log("byte-subclass", pair instanceof Uint8Array, pair instanceof Bytes, pair.length, pair.total(),
  [...pair].join(","));

// A property descriptor's fields are read with Get, so getters and inherited fields count, and
// Object.defineProperties reads every descriptor before it defines any property.
{
  const log: string[] = [];
  const descriptor: any = {
    get enumerable() { log.push("enumerable"); return true; },
    get value() { log.push("value"); return 7; },
    get writable() { log.push("writable"); return false; },
  };
  const target: any = {};
  Object.defineProperty(target, "x", descriptor);
  const read = Object.getOwnPropertyDescriptor(target, "x");
  Object.defineProperty(target, "y", Object.create({ value: 3 }));
  console.log("descriptor-getters", log.join(","), target.x, read?.enumerable, read?.writable, read?.configurable,
    target.y);
  const fields: string[] = [];
  const properties: any = {
    get a() { fields.push("a"); return { value: 1, enumerable: true }; },
    b: { get value() { fields.push("b.value"); return 2; } },
  };
  const defined: any = Object.defineProperties({}, properties);
  const made: any = Object.create({ base: 1 }, { c: { get value() { return 3; }, enumerable: true } });
  console.log("descriptor-properties", fields.join(","), defined.a, defined.b, Object.keys(defined).join(","),
    made.c, made.base, JSON.stringify(made));
  const partial: any = {};
  try {
    Object.defineProperties(partial, { first: { value: 1 }, second: { get: 5 } } as any);
  } catch (error) {
    console.log("descriptor-all-or-nothing", (error as Error).name, "first" in partial);
  }
  const writableGetter: any = { value: 7 };
  Object.defineProperty(writableGetter, "writable", { get: () => true, enumerable: true });
  const parsed: any = JSON.parse("{}");
  Object.defineProperty(parsed, "0", writableGetter);
  console.log("descriptor-inherited-getter", parsed[0], Object.getOwnPropertyDescriptor(parsed, "0")?.writable);
  const show = (define: () => void) => {
    try { define(); return "ok"; } catch (error) { return (error as Error).name + ": " + (error as Error).message; }
  };
  const primitive: any = 5;
  console.log("descriptor-errors", show(() => Object.defineProperty({}, "a", primitive)));
  console.log("descriptor-errors", show(() => Object.defineProperty(primitive, "a", { value: 1 })));
  console.log("descriptor-errors", show(() => Object.defineProperty({}, "a", { get: primitive } as any)));
  console.log("descriptor-errors", show(() => Object.defineProperty({}, "a", { get() { return 1; }, value: 2 } as any)));
  console.log("descriptor-errors", show(() => Object.defineProperties(primitive, {})));
  console.log("descriptor-errors", show(() => Object.defineProperties({}, { a: primitive })));
}

// Object.defineProperties takes symbol keys and checks each key's enumerability when it reaches
// it, and Object.assign writes a string source's characters through setters.
{
  const tag = Symbol("tag");
  const symbolic: any = JSON.parse("{}");
  symbolic[tag] = { value: 7 };
  const symbolTarget: any = Object.defineProperties({}, symbolic);
  const late: any = {
    get a() { Object.defineProperty(this, "b", { enumerable: false }); return { value: 1 }; },
    b: { value: 2 },
  };
  const lateTarget: any = Object.defineProperties({}, late);
  let calls = 0;
  const setter: any = {};
  Object.defineProperty(setter, "0", { set(text: string) { calls += text.length; } });
  Object.assign(setter, "x");
  console.log("define-properties-keys", symbolTarget[tag], lateTarget.a, typeof lateTarget.b, calls);
}

// Conversions call Symbol.toPrimitive first, String converts a symbol, join reads the length
// before it converts the separator, and builtin methods reached through a dynamic value are
// Node's.
{
  const exotic: any = {
    [Symbol.toPrimitive](hint: string) { return "symbol:" + hint; },
    toString() { return "str"; },
    valueOf() { return 12; },
  };
  const symbol: any = Symbol("x");
  const growing: any = JSON.parse("[1,2]");
  const separator: any = { toString() { growing.push(3); return "|"; } };
  const holder: any = JSON.parse("{}");
  holder.when = new Date(5);
  holder.bytes = new Uint8Array([1, 2]);
  console.log("to-primitive-order", String(exotic), exotic + 1, String(symbol), growing.join(separator),
    holder.when - 1, JSON.stringify(holder.when), String(holder.bytes), holder.bytes.join("-"),
    holder.bytes.toString === Array.prototype.toString);
}

// A dynamic value's built-in methods are found by computed key and through a descriptor, and a
// function in a nested array of a dynamic object stays callable.
{
  const list: any = JSON.parse("[1]");
  const text: any = JSON.parse("\"ab\"");
  const method: string = JSON.parse("\"push\"");
  const code = "charCodeAt";
  list[method](2);
  const holder: any = JSON.parse("{}");
  holder.nested = [[() => 4]];
  const finite: any = Object.getOwnPropertyDescriptor(Number, "isFinite");
  const when: any = JSON.parse("1");
  console.log("dynamic-builtins", list.length, typeof list["join"], text[code](1), typeof holder.nested[0][0],
    holder.nested[0][0](), finite.value(1), when instanceof Date);
}

// Whether a built-in function is installed shows through `in`, `Object.hasOwn` and key lists, and
// `Reflect.apply` and `Function.prototype.apply` read an array-like argument list by index.
{
  const increment: any = (x: number) => x + 1;
  const list: any = { 0: 7, length: 1 };
  const name: any = JSON.parse("\"isFinite\"");
  const number: any = Number;
  console.log("builtin-presence", Reflect.apply(increment, null, list), increment.apply(null, list), name in number,
    Object.hasOwn(number, name), Reflect.ownKeys(number).includes(name), "toJSON" in new Date(0));
}
{
  // A definition keeps the attributes it omits, so an enumerable built-in keeps its function,
  // and Object.assign copies it.
  const enumerableJoin: any = { join: { enumerable: true } };
  Object.defineProperties(Array.prototype, enumerableJoin);
  const copied: any = Object.assign({}, Array.prototype);
  console.log("enumerable-builtin", typeof copied.join, Object.keys(copied).join(","));
}
{
  // String.prototype, Date.prototype and byte view methods read from dynamic values call the
  // catalog's methods, converting the receiver and arguments as Node does.
  const text: any = JSON.parse('" Abc "');
  const holder: any = JSON.parse("{}");
  holder.date = new Date(86400000 * 3 + 3600000);
  holder.bytes = new Uint8Array([1, 2, 3]);
  const date: any = holder.date;
  const bytes: any = holder.bytes;
  let caught = "";
  try { String.prototype.trim.call(null); } catch (e) { caught = (e as Error).name + ":" + (e as Error).message; }
  console.log("dynamic-methods", text.trim().endsWith("c"), text.padStart(7, "*"), text.padEnd(7), text.at(-2),
    text.indexOf("b"), text.slice(1, 3), text.toUpperCase(), text.repeat(2).length, text.endsWith("c", null),
    text.includes("b", undefined), text.charAt(), text.substring(4, 1), text.lastIndexOf(" "));
  console.log("dynamic-methods", date.getUTCDay(), date.getUTCHours(), date.toISOString(), date.getTime(),
    date.valueOf(), JSON.stringify(date), bytes.slice(1).join(), bytes.fill(9, 2) === bytes, bytes.join(),
    bytes.length, caught, text.trimStart.length, text.padStart.length);
}
{
  // A hole reads what the array's prototype chain holds at its index, in every reader.
  const holes: any = JSON.parse("[0,1]");
  const arrayPrototype: any = Object.getPrototypeOf(holes);
  delete holes[0];
  arrayPrototype[0] = "7";
  const increment: any = (x: string, y: number) => x + y;
  const read: any[] = [];
  for (const x of holes) read.push(x);
  console.log("inherited-holes", holes[0], holes.join("-"), String([...holes]), String(read), Array.from(holes).join(),
    JSON.stringify(holes), Reflect.apply(increment, null, holes));
  delete arrayPrototype[0];
}
// A class value is its constructor object: it holds the static methods and fields, so a write
// through an alias is what the class name reads.
class Scale {
  static factor = 2;
  static apply(n: number) { return n * Scale.factor; }
}
{
  const alias = Scale;
  alias.factor = 3;
  const dynamic: any = Scale;
  const holder = { Scale };
  const a1 = alias.apply(2);
  const f1 = Scale.factor;
  const f2 = dynamic.factor;
  const t1 = typeof dynamic.apply;
  const h1 = holder.Scale.apply(1);
  dynamic.apply = (n: number) => n + 100;
  console.log("class-statics", a1, f1, f2, t1, h1, Scale.apply(2), dynamic.apply(2), Object.keys(Scale).join());
}
{
  // Dynamic iteration shares the iterator protocol across for-of, spread, Array.from and Uint8Array.
  const a: any = JSON.parse("[1,2,3]");
  const f: any = a[Symbol.iterator];
  const it: any = f.call(a);
  const proto: any = Object.getPrototypeOf(a);
  const origIter: any = proto[Symbol.iterator];
  proto[Symbol.iterator] = function* () { yield 7; };
  const fromProto: any[] = [];
  for (const x of a) fromProto.push(x);
  const spreadProto = [...a].join(",");
  const arrayFromProto = Array.from(a).join(",");
  a[Symbol.iterator] = function* () { yield 8; yield 9; };
  const fromOwn: any[] = [];
  for (const x of a) fromOwn.push(x);
  const ownBytes = String(new Uint8Array(a));
  delete a[Symbol.iterator];
  const src: any = JSON.parse("[0,2]");
  src[0] = { valueOf() { src[1] = 9; return 5; } };
  proto[Symbol.iterator] = null;
  const disabledBytes = new Uint8Array(src);
  let disabledErr = "";
  try { for (const x of src) disabledErr += x; } catch (e) { disabledErr = (e as Error).name; }
  proto[Symbol.iterator] = origIter;
  const s: any = JSON.parse('"ab"');
  const b: any = new Uint8Array([4, 5]);
  const setHolder: any = JSON.parse("{}");
  setHolder.items = new Set([7]);
  setHolder.cb = (v: any) => v;
  const fromSet: any[] = [];
  for (const x of setHolder.items) fromSet.push(x);
  console.log("dynamic-iterators", typeof f, f === a.values, Symbol.iterator in a,
    JSON.stringify(it.next()), typeof it.next, typeof it.return, Object.prototype.toString.call(it),
    fromProto.join(","), spreadProto, arrayFromProto, fromOwn.join(","), ownBytes,
    disabledBytes[0] + ":" + disabledBytes[1], disabledErr,
    JSON.stringify(s[Symbol.iterator]().next()), JSON.stringify(b[Symbol.iterator]().next()),
    typeof b.values, typeof b.entries, fromSet.join(",") + setHolder.cb("!"));
}
{
  // Every function object exposes its ECMAScript name and length from a single static table.
  function declared(a: number, b = 1) { return a + b; }
  const expr: any = function namedExpr() {};
  const anon: any = [() => 1][0];
  const k = "dynKey";
  const kg = "dynGet";
  const sym = Symbol("mySym");
  class NamedClass {
    static make() {}
    run() {}
    get size() { return 1; }
    set size(_v: number) {}
    [k]() {}
    [sym]() {}
    get [kg]() { return 2; }
  }
  const anonClass: any = [class {}][0];
  const obj: any = {
    [k]: () => 1,
    [sym]: () => 2,
    [k + "Named"]: function explicit() {},
    get g() { return 3; },
    set g(_v: number) {},
    get [kg]() { return 4; },
  };
  const desc = Object.getOwnPropertyDescriptor(declared, "name")!;
  const getDesc = Object.getOwnPropertyDescriptor(NamedClass.prototype, "size")!;
  const compGetDesc = Object.getOwnPropertyDescriptor(NamedClass.prototype, kg)!;
  const objGetDesc = Object.getOwnPropertyDescriptor(obj, "g")!;
  const objCompGetDesc = Object.getOwnPropertyDescriptor(obj, kg)!;
  const arrValues: any = Array.prototype.values;
  function __obj_method_abc_123() {}
  const compMethodObj: any = { [k]() {} };
  const genClosed: string[] = [];
  function* closable() {
    try { yield 10; yield 20; } finally { genClosed.push("closed"); }
  }
  const genIter: any = closable();
  for (const x of genIter) { genClosed.push(String(x)); break; }
  const iterDestr: any = JSON.parse("[10,20]");
  iterDestr[Symbol.iterator] = closable;
  const [firstOnly] = iterDestr;
  let closeGetterCount = 0;
  let bodyErrMsg = "";
  const throwingClose: any = JSON.parse("[]");
  throwingClose[Symbol.iterator] = () => ({
    next() { return { value: 1, done: false }; },
    get return() { closeGetterCount++; throw new Error("cleanup"); },
  });
  try { for (const _item of throwingClose) throw new Error("body"); } catch (e) { bodyErrMsg = (e as Error).message; }
  const borrowedNext = Array.prototype.values.call({ get length() { return 1; }, get 0() { return 42; } }).next();
  const tagged: any = {};
  Object.defineProperty(tagged, Symbol.toStringTag, { get() { return "Mine"; } });
  const byteIdx = new Uint8Array([7, 8]);
  const symKey: any = Symbol.iterator;
  class BaseStat {
    static x = 3;
    static f() { return 7; }
    read() { return 7; }
    "7"() { return 42; }
  }
  class ChildStat extends BaseStat {}
  const readerInst: any = new BaseStat();
  const readKey = "read";
  const childCtor: any = ChildStat;
  const directInherited = ChildStat.f();
  const aliasInherited = childCtor.f();
  readerInst.constructor.f = () => 8;
  const afterCtorWrite = BaseStat.f() + ":" + readerInst.constructor.f();
  BaseStat.x++;
  const staticFieldVal = BaseStat["x"];
  const delCtor: any = BaseStat;
  const delOk = delete delCtor.f;
  let afterDel = "";
  try { afterDel = String(BaseStat.f()); } catch (e) { afterDel = (e as Error).name; }
  let elideSteps = 0;
  let elideCloses = 0;
  const elideIter: any = JSON.parse("[]");
  elideIter[Symbol.iterator] = () => ({
    next() { elideSteps++; return { done: false, get value() { throw new Error("value"); } }; },
    return() { elideCloses++; return {}; },
  });
  const [,] = elideIter;
  class BaseThis {
    static n = 7;
    static get(): number { return this.n; }
  }
  class ChildThis extends BaseThis {
    static n = 9;
  }
  const dvEnum = new DataView(new ArrayBuffer(4));
  Object.defineProperty(dvEnum, "foo", { value: 7, enumerable: true });
  const bytesNoProto: any = new Uint8Array([5, 6]);
  const tagBefore = Object.prototype.toString.call(bytesNoProto);
  Object.setPrototypeOf(bytesNoProto, null);
  const tagAfter = Object.prototype.toString.call(bytesNoProto);
  const iterNums = [1, 2];
  const arrProto: any = Object.getPrototypeOf(iterNums);
  const origArrIter = arrProto[Symbol.iterator];
  arrProto[Symbol["iterator"]] = function* () { yield "nine"; };
  let yieldedType = "";
  for (const item of iterNums) { yieldedType = typeof item; break; }
  const spreadRes = [...iterNums].join(",");
  const fromRes = Array.from(iterNums).join(",");
  arrProto[Symbol.iterator] = origArrIter;
  console.log("function-name",
    declared.name, declared.length, expr.name, anon.name,
    NamedClass.name, NamedClass.make.name, NamedClass.prototype.run.name,
    getDesc.get!.name, getDesc.set!.name, NamedClass.prototype[k].name, NamedClass.prototype[sym].name,
    compGetDesc.get!.name, anonClass.name,
    obj[k].name, obj[sym].name, obj[k + "Named"].name,
    objGetDesc.get!.name, objGetDesc.set!.name, objCompGetDesc.get!.name,
    arrValues.name, Object.getOwnPropertyNames(declared).join(","),
    desc.writable, desc.enumerable, desc.configurable,
    __obj_method_abc_123.name, compMethodObj[k].name,
    genClosed.join(","), firstOnly, bodyErrMsg + ":" + closeGetterCount, JSON.stringify(borrowedNext),
    Object.prototype.toString.call(tagged), byteIdx["0"], typeof byteIdx[symKey],
    readerInst[readKey](), readerInst[7](), directInherited, aliasInherited, afterCtorWrite,
    staticFieldVal, delOk + ":" + afterDel, elideSteps + ":" + elideCloses,
    ChildThis.get(), Object.keys(dvEnum).join(",") + ":" + JSON.stringify(dvEnum),
    tagBefore + ":" + tagAfter, yieldedType + ":" + spreadRes + ":" + fromRes);
}
