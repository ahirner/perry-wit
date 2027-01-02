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
// Each generator function has its own extensible `prototype` without `constructor`, which its
// generator objects inherit from, and each evaluation of a generator function expression or
// declaration its own.
const generatorPrototype: any = Object.getPrototypeOf(delegated);
const makeGenerator = () => function* () { yield 1; };
const declareGenerator = () => { function* declared() { yield 1; } return declared; };
const madeA: any = makeGenerator();
const madeB: any = makeGenerator();
const plainFunction: any = increment;
const classValue: any = CounterBase;
console.log("generator-prototypes", generatorPrototype === Object.getPrototypeOf(delegated),
  generatorPrototype === Object.getPrototypeOf(nestedGenerator(1)), generatorPrototype === (delegatingGenerator as any).prototype,
  Object.isExtensible(generatorPrototype), Object.isExtensible(Object.getPrototypeOf(generatorPrototype)),
  Object.hasOwn(generatorPrototype, "constructor"), Reflect.ownKeys(delegatingGenerator).join(),
  JSON.stringify(Object.getOwnPropertyDescriptor(delegatingGenerator, "prototype")),
  JSON.stringify(Object.getOwnPropertyDescriptor(plainFunction, "prototype")),
  JSON.stringify(Object.getOwnPropertyDescriptor(classValue, "prototype")),
  (() => { try { return new (delegatingGenerator as any)(1); } catch (e) { return (e as Error).name; } })(),
  madeA.prototype === madeB.prototype, Object.getPrototypeOf(madeA()) === madeA.prototype,
  declareGenerator() === declareGenerator(), declareGenerator().prototype === declareGenerator().prototype,
  declareGenerator().name);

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
  console.log("descriptor-errors", show(() => Object.defineProperty(Object.freeze(JSON.parse('{"a":1}')), "a", { value: 2 })),
    show(() => Object.defineProperty(Object.defineProperty(JSON.parse("{}"), Symbol.for("k"), { value: 1 }), Symbol.for("k"), { value: 2 })));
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

{
  const first = [1], later = [2];
  let saved: any, trace = "";
  const proto = { set item(value: any) { trace += "s"; saved = value; } };
  const source: any = {
    get item() {
      trace += "g";
      delete this.gone;
      Object.defineProperty(this, "later", { enumerable: true });
      this.added = 4;
      return first;
    },
    gone: 1,
  };
  Object.defineProperty(source, "later", { value: later, configurable: true });
  const receiver = Object.create(proto);
  Object.assign(receiver, source);
  saved[0] = undefined;
  receiver.later[0] = undefined;
  const copy: any = { __proto__: proto, ...source };
  console.log("copy-accessors", trace, first[0], later[0], Object.keys(receiver).join(),
    Object.keys(copy).join(), copy.item === first);
}

{
  const direct = [1], described = [2], thrown = [3];
  let calls = 0;
  const source: any = { get item() { calls++; return direct; } };
  const target: any = {};
  const descriptor = Object.getOwnPropertyDescriptor(source, "item");
  console.log("has-accessor", Reflect.has(source, "item"), typeof descriptor?.get, calls);
  source.item[0] = undefined;
  Object.defineProperty(target, "x", { get value() { return described; } });
  target.x[0] = undefined;
  function copy(o: any): any {
    try { return { ...o }; } catch (reason) { return { reason }; }
  }
  copy({ get x() { throw thrown; } }).reason[0] = undefined;
  function extend(key: string, value: any) {
    const record = { a: 1 };
    Object.defineProperty(record, key, { get() { return value; }, enumerable: true });
    return copy(record);
  }
  const extra = [4];
  extend("later", extra).later[0] = undefined;
  console.log("accessor-aliases", calls, direct[0], described[0], thrown[0], extra[0]);
}

{
  class Holder {
    get row(): any { return (this as any).saved; }
    set row(value: any) { (this as any).saved = value; }
  }
  class Child extends Holder {
    replace(key: "row", value: any) {
      super[key] = value;
      return super[key];
    }
  }
  const row = [1];
  new Child().replace("row", row)[0] = undefined;
  console.log("super-accessor", row[0]);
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
  // A definition keeps the attributes it omits, so a method made enumerable keeps its function,
  // and Object.assign copies it. Built-in prototypes are frozen, so the same definition throws.
  const host: any = JSON.parse("{}");
  Object.defineProperty(host, "join", { value: () => "joined", writable: true, configurable: true });
  const enumerableJoin: any = { join: { enumerable: true } };
  Object.defineProperties(host, enumerableJoin);
  const copied: any = Object.assign({}, host);
  let frozen = "";
  try { Object.defineProperties(Array.prototype, enumerableJoin); } catch (e) { frozen = (e as Error).name; }
  console.log("enumerable-builtin", copied.join(), Object.keys(copied).join(","), frozen,
    Object.keys(Object.assign({}, Array.prototype)).length);
}
{
  // Built-in objects are frozen as under `node --frozen-intrinsics`, so changing one throws,
  // while a function's own `call` still replaces the built-in one. A definition of a
  // non-configurable property succeeds only when it changes nothing but a writable value.
  const results: string[] = [];
  const attempt = (label: string, action: () => unknown) => {
    try { action(); results.push(label + ":ok"); } catch (e) { results.push(label + ":" + (e as Error).name); }
  };
  const arrayProto: any = Object.getPrototypeOf([]);
  const functionProto: any = Object.getPrototypeOf(attempt);
  const objectProto: any = Object.prototype;
  const key = ["to", "String"].join("");
  attempt("iterator", () => { arrayProto[Symbol.iterator] = null; });
  attempt("toJSON", () => Object.defineProperty(Object.prototype, "toJSON", { value: () => 1 }));
  attempt("setPrototypeOf", () => Object.setPrototypeOf(arrayProto, null));
  attempt("delete", () => delete arrayProto.push);
  attempt("deleteKey", () => delete objectProto[key]);
  attempt("deleteAbsent", () => delete arrayProto.absent);
  attempt("add", () => { arrayProto.extra = 1; });
  attempt("assign", () => Object.assign(arrayProto, { x: 1 }));
  attempt("call", () => { functionProto.call = () => 42; });
  attempt("endsWith", () => { (String.prototype as any).endsWith = () => false; });
  attempt("same", () => Object.defineProperty(arrayProto, "push", { enumerable: false }));
  const fixed: any = JSON.parse("{}");
  Object.defineProperty(fixed, "a", { value: 1 });
  attempt("fixedSame", () => Object.defineProperty(fixed, "a", { value: 1, writable: false }));
  attempt("fixedValue", () => Object.defineProperty(fixed, "a", { value: 2 }));
  attempt("fixedAccessor", () => Object.defineProperty(fixed, "a", { get: () => 1 }));
  attempt("fixedEnumerable", () => Object.defineProperty(fixed, "a", { enumerable: true }));
  attempt("frozenSame", () => Object.defineProperty(Object.freeze({ b: 1 }), "b", { value: 1 }));
  function add(a: number, b: number) { return a + b; }
  function own(a: number) { return a + 1; }
  Object.defineProperty(own, "call", { value: () => "own call" });
  const orphan: any = JSON.parse("[1]");
  Object.setPrototypeOf(orphan, null);
  attempt("orphan", () => { for (const x of orphan) results.push(String(x)); });
  console.log("frozen-intrinsics", results.join(" "), [1, 2].join(), JSON.stringify({ n: 3 }), add.call(null, 1, 2),
    own.call(null, 1), "ab".endsWith("b"), typeof [].push, typeof objectProto[key],
    JSON.stringify(Object.getOwnPropertyDescriptor(fixed, "a")));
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
  // A built-in constructor's `prototype` is the object its instances inherit from.
  const typedPrototype: any = Uint8Array.prototype;
  console.log("builtin-prototypes", typedPrototype === Object.getPrototypeOf(bytes), typedPrototype.constructor === Uint8Array,
    Object.getPrototypeOf(typedPrototype) === Object.getPrototypeOf(Uint8Array).prototype, RangeError.prototype.name,
    bytes.toBase64(), typedPrototype.constructor.fromBase64("AQI=").join());
}
{
  // A hole reads what the array's prototype chain holds at its index, in every reader.
  const holes: any = JSON.parse("[0,1]");
  const arrayPrototype: any = Object.create(Object.getPrototypeOf(holes));
  Object.setPrototypeOf(holes, arrayPrototype);
  delete holes[0];
  arrayPrototype[0] = "7";
  const increment: any = (x: string, y: number) => x + y;
  const read: any[] = [];
  for (const x of holes) read.push(x);
  console.log("inherited-holes", holes[0], holes.join("-"), String([...holes]), String(read), Array.from(holes).join(),
    JSON.stringify(holes), Reflect.apply(increment, null, holes));
  const native = [1, 2];
  delete native[1];
  Reflect.setPrototypeOf(native, new Uint16Array([5, 6, 7]));
  console.log("inherited-indices", native[1], native[2], Array.prototype.join.call(native),
    1 in native, 2 in native, 3 in native, Object.hasOwn(native, 1));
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
  // Built-in prototypes are frozen, so a user prototype between the array and
  // Array.prototype replaces the iterator.
  const proto: any = Object.create(Object.getPrototypeOf(a));
  const origIter: any = proto[Symbol.iterator];
  Object.setPrototypeOf(a, proto);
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
  Object.setPrototypeOf(src, proto);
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
  const compMethodObj: any = { [k]() {}, computed_0() {} };
  const genClosed: string[] = [];
  function* closable() {
    try { yield 10; yield 20; } finally { genClosed.push("closed"); }
  }
  function* firstOfEachRow() {
    rows: for (const n of closable()) {
      for (const m of [1, 2]) {
        if (m === 2) continue rows;
        yield n + m;
      }
    }
  }
  const firstItems: number[] = [];
  for (const n of firstOfEachRow()) firstItems.push(n);
  console.log("labeled-generator", firstItems.join(","));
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
    static get value(): number { return this.n; }
    static set value(n: number) { this.n = n; }
    get value(): number { return 1; }
  }
  class ChildThis extends BaseThis {
    static n = 9;
    static get value(): number { return super.value; }
    static set value(n: number) { super.value = n; }
    static inherited = (step: number) => super.get() + step;
  }
  console.log("member-home", ChildThis.value++, BaseThis.value, ChildThis.value, new ChildThis().value,
    ChildThis.inherited(1));
  const dvEnum = new DataView(new ArrayBuffer(4));
  Object.defineProperty(dvEnum, "foo", { value: 7, enumerable: true });
  const bytesNoProto: any = new Uint8Array([5, 6]);
  const tagBefore = Object.prototype.toString.call(bytesNoProto);
  Object.setPrototypeOf(bytesNoProto, null);
  const tagAfter = Object.prototype.toString.call(bytesNoProto);
  const iterNums = [1, 2];
  const arrProto: any = Object.getPrototypeOf(iterNums);
  let replaced = "";
  try { arrProto[Symbol["iterator"]] = function* () { yield "nine"; }; } catch (e) { replaced = (e as Error).name; }
  let yieldedType = "";
  for (const item of iterNums) { yieldedType = typeof item; break; }
  const spreadRes = [...iterNums].join(",");
  const fromRes = Array.from(iterNums).join(",");
  console.log("function-name",
    declared.name, declared.length, ["name", "length"].map(key => (declared as any)[key]).join(":"),
    expr.name, anon.name,
    NamedClass.name, NamedClass.make.name, NamedClass.prototype.run.name,
    getDesc.get!.name, getDesc.set!.name, NamedClass.prototype[k].name, NamedClass.prototype[sym].name,
    compGetDesc.get!.name, anonClass.name,
    obj[k].name, obj[sym].name, obj[k + "Named"].name,
    objGetDesc.get!.name, objGetDesc.set!.name, objCompGetDesc.get!.name,
    arrValues.name, Object.getOwnPropertyNames(declared).join(","),
    desc.writable, desc.enumerable, desc.configurable,
    __obj_method_abc_123.name, compMethodObj[k].name, compMethodObj.computed_0.name,
    genClosed.join(","), firstOnly, bodyErrMsg + ":" + closeGetterCount, JSON.stringify(borrowedNext),
    Object.prototype.toString.call(tagged), byteIdx["0"], typeof byteIdx[symKey],
    readerInst[readKey](), readerInst[7](), directInherited, aliasInherited, afterCtorWrite,
    staticFieldVal, delOk + ":" + afterDel, elideSteps + ":" + elideCloses,
    ChildThis.get(), Object.keys(dvEnum).join(",") + ":" + JSON.stringify(dvEnum),
    tagBefore + ":" + tagAfter, replaced + ":" + yieldedType + ":" + spreadRes + ":" + fromRes);
}
{
  // Reflect checks its target and converts keys with ToPropertyKey; Reflect.get and
  // Reflect.set with a receiver walk the prototype chain and call accessors on the receiver.
  const t = (f: () => unknown) => { try { return String(f()); } catch (e) { return (e as Error).name; } };
  const key = { toString() { return "a"; } };
  const base: any = JSON.parse("{}");
  Object.defineProperty(base, "g", { get() { return (this as any).tag; } });
  Object.defineProperty(base, "s", { set(v: number) { (this as any).seen = v; } });
  const child: any = Object.create(base);
  const receiver: any = JSON.parse('{"tag":"receiver"}');
  const xs = [1, 2];
  const flags = [true];
  console.log("reflect", t(() => Reflect.get(child, "g", receiver)), t(() => Reflect.set(child, "s", 5, receiver)), receiver.seen,
    t(() => Reflect.has(child, key as any)), t(() => Reflect.get(1 as any, "a")), t(() => Reflect.ownKeys(receiver).join()),
    t(() => Reflect.defineProperty(xs, "3", { value: 4, writable: true, enumerable: true, configurable: true })),
    xs.length, 2 in xs, JSON.stringify(xs), t(() => Reflect.set(flags, "length", 3)), flags.length, 1 in flags,
    t(() => Reflect.deleteProperty(xs, "0")), xs.join("-"), t(() => Reflect.isExtensible(Object.preventExtensions({}))),
    t(() => JSON.stringify(Reflect.getOwnPropertyDescriptor(receiver, key as any))));
  // A byte view's elements ignore its `length` property, a DataView has none, and Reflect's
  // functions are found under a computed literal key too.
  const bytes: any = new Uint8Array([5]);
  let lengthReads = 0;
  Object.defineProperty(bytes, "length", { get() { lengthReads++; return 0; } });
  const view = new DataView(new ArrayBuffer(4));
  Object.defineProperty(view, "first", {
    enumerable: true,
    get() { Object.defineProperty(view, "second", { enumerable: false }); return 1; },
  });
  Object.defineProperty(view, "second", { value: 2, enumerable: true, configurable: true });
  console.log("data-view-values", JSON.stringify(Object.values(view)));
  const byteReceiver: any = JSON.parse("{}");
  const viewReceiver: any = JSON.parse("{}");
  // A byte view of an array whose elements have dynamic types converts each with ToNumber.
  const converted = new Uint8Array(JSON.parse('["7", true, null, "x"]') as any[]);
  console.log("byte-input", converted.length, converted[0], converted[1], converted[2], converted[3]);
  console.log("reflect-views", Reflect.set(bytes, "0", 9, byteReceiver), lengthReads, byteReceiver[0],
    Reflect.set(new DataView(new ArrayBuffer(4)), "0", 9, viewReceiver), viewReceiver[0], Reflect["get"](receiver, "tag"),
    t(() => Reflect.defineProperty(xs, "length", { configurable: true })), t(() => Reflect.defineProperty(xs, "length", { enumerable: true })),
    t(() => Reflect.defineProperty(Object.freeze([1]), "0", { value: 2 })), t(() => Reflect.defineProperty(Object.seal([1]), "0", { value: 2 })),
    t(() => Reflect.defineProperty(Object.preventExtensions([1]), "1", { value: 2, writable: true, enumerable: true, configurable: true })),
    t(() => Reflect.defineProperty(Object.seal([1, 2]), "length", { value: 0 })));

  // ArraySetLength partial truncation preserves requested writable: false, reconfigured array
  // elements/records observe exact descriptor semantics, and length coerces twice (ToUint32, ToNumber).
  const partial = [10, 20, 30];
  Object.defineProperty(partial, "1", { configurable: false });
  const shrunk = Reflect.defineProperty(partial, "length", { value: 1, writable: false });
  const partialLen = Object.getOwnPropertyDescriptor(partial, "length");
  const single = [42];
  Object.defineProperty(single, "0", { value: 7, writable: false, enumerable: false, configurable: false });
  const sparse = [1, , 3];
  let acc = 5;
  Object.defineProperty(sparse, "1", { get() { return acc; }, set(v: number) { acc = v; }, enumerable: true, configurable: true });
  sparse[1] = 8;
  const closedRecord = { property: 1 };
  Object.defineProperty(closedRecord, "property", { value: 1001, writable: false, enumerable: false, configurable: false });
  let calls = 0;
  const lateFreeze = [1, 2];
  const lengthCoercer = {
    valueOf() {
      calls++;
      if (calls !== 1) Object.defineProperty(lateFreeze, "length", { writable: false });
      return lateFreeze.length;
    },
  };
  const dpErr = t(() => Object.defineProperty(lateFreeze, "length", { value: lengthCoercer, writable: true }));
  const dpCalls = calls;
  const lateReflect = [1, 2];
  calls = 0;
  const reflectRes = Reflect.defineProperty(lateReflect, "length", {
    value: {
      valueOf() {
        calls++;
        if (calls !== 1) Object.defineProperty(lateReflect, "length", { writable: false });
        return lateReflect.length;
      },
    },
    writable: true,
  });
  const hints: string[] = [];
  const setArr = [1, 2, 3];
  const primLen: any = {};
  primLen[Symbol.toPrimitive] = (hint: string) => {
    hints.push(hint);
    Object.defineProperty(setArr, "length", { writable: false });
    return 0;
  };
  const setErr = t(() => { setArr.length = primLen; });
  const setHints = hints.join(",");
  const unchanged = [1, 2];
  const length: any = { valueOf() {
    Object.defineProperty(unchanged, "length", { writable: false });
    return 2;
  } };
  const sameLength = t(() => (unchanged.length = length) === length);
  const arrayLike: any = {};
  Object.defineProperty(arrayLike, "length", { value: 0 });
  const pushError = t(() => Array.prototype.push.call(arrayLike, "B"));
  const blocked: any = { length: 0 };
  Object.defineProperty(blocked, "1", { value: "barrier" });
  const partialPush = t(() => Array.prototype.push.call(blocked, "A", "B", "C"));
  const invalid: any = { length: 1n };
  const invalidPush = t(() => Array.prototype.push.call(invalid, "A"));
  const last = 4294967294;
  const indexed: any = JSON.parse("[1]");
  indexed[last] = 2;
  const resized: any = JSON.parse("[1]");
  resized.length = last;
  const far: any = Reflect.construct(Array, [4294967295]);
  far[4294967294] = "last";
  Object.defineProperty(far, "3000000000", { value: "pinned" });
  const keysBefore = Object.getOwnPropertyNames(far).join();
  const truncated = Reflect.defineProperty(far, "length", { value: 3000000000, writable: false });
  const reflectSetArr = [1, 2, 3];
  const rHints: string[] = [];
  const rPrimLen: any = {};
  rPrimLen[Symbol.toPrimitive] = (hint: string) => {
    rHints.push(hint);
    Object.defineProperty(reflectSetArr, "length", { writable: false });
    return 0;
  };
  const rSetRes = Reflect.set(reflectSetArr, "length", rPrimLen);
  console.log(
    "array-descriptors",
    shrunk,
    partial.length,
    2 in partial,
    partialLen?.writable,
    single[0],
    [single].join(),
    Object.keys(single).join(","),
    JSON.stringify(single),
    t(() => { single[0] = 9; }),
    sparse[1],
    JSON.stringify(sparse),
    JSON.stringify(Object.getOwnPropertyDescriptor(closedRecord, "property")),
    dpErr,
    dpCalls,
    reflectRes,
    calls,
    setErr,
    setHints,
    sameLength,
    pushError,
    arrayLike[0],
    partialPush,
    blocked[0], blocked[2], blocked.length,
    invalidPush,
    0 in invalid, typeof invalid.length,
    indexed.length, indexed[last], resized.length, Reflect.construct(Array, [last]).length,
    keysBefore,
    truncated,
    far.length,
    far[3000000000],
    far[4294967294],
    Object.getOwnPropertyDescriptor(far, "length")?.writable,
    rSetRes,
    rHints.join(","),
  );
}
{
  // Integrity levels, nullish conversions and object keys converted with their `toString`.
  const t = (f: () => unknown) => { try { return String(f()); } catch (e) { return (e as Error).name; } };
  const sealed: any = Object.seal(JSON.parse('{"a":1}'));
  const frozen: any = Object.freeze(JSON.parse('{"b":2}'));
  const closed: any = Object.preventExtensions(JSON.parse('{"c":3}'));
  sealed.a = 5;
  const one: any = JSON.parse("1");
  const none = one > 5 ? { a: 1 } : null;
  let visited = 0;
  for (const _k in none) visited++;
  const key = { toString() { return "a"; } };
  const parsed: any = JSON.parse('{"a":1,"b":2}');
  console.log("integrity", Object.isSealed(sealed), Object.isFrozen(frozen), Object.isFrozen(sealed), Object.isExtensible(closed),
    sealed.a, t(() => delete sealed.a), t(() => { frozen.b = 3; }), t(() => { closed.d = 4; }), visited, (() => { try { return Object.keys(none!).length; } catch (e) { return (e as Error).message; } })(),
    t(() => parsed[key as any]), t(() => delete parsed[key as any]), JSON.stringify(parsed));
  const indexed = [1];
  const fraction = 1.5;
  indexed[fraction] = 4;
  const names: string[] = [];
  for (const name in indexed) names.push(name);
  const log: string[] = [];
  const probe = { toString() { log.push("key"); return "1.5"; } };
  const lookup = (target: any) => { log.push("target"); return target; };
  console.log("numeric-property", names.join(), (probe as any) in lookup(indexed),
    t(() => (probe as any) in lookup(0)), log.join(), indexed.hasOwnProperty(fraction),
    indexed.length, indexed[fraction], delete indexed[fraction], fraction in indexed);
  // splice runs its steps in order, so a step that the integrity level refuses leaves the earlier
  // ones done; a byte view that cannot be frozen is still made non-extensible.
  const spliced = (level: number, f: (xs: number[]) => unknown) => {
    const xs = [1, 2, 3, 4];
    if (level === 0) Object.preventExtensions(xs);
    else if (level === 1) Object.seal(xs);
    else Object.freeze(xs);
    return t(() => f(xs)) + "=" + xs.join("");
  };
  const view: any = new Uint8Array(1);
  const viewWithProperty: any = new Uint8Array(1);
  Object.defineProperty(viewWithProperty, "p", { value: 1, configurable: true });
  Object.preventExtensions(viewWithProperty);
  console.log("integrity-splice", spliced(1, (xs) => xs.splice(1, 1, 7)), spliced(1, (xs) => xs.splice(0, 1)),
    spliced(1, (xs) => xs.splice(0, 2, 9)), spliced(1, (xs) => xs.splice(2, 2, 7, 8, 9)),
    spliced(0, (xs) => xs.splice(0, 1)), spliced(0, (xs) => xs.splice(0, 1, 7, 8)),
    spliced(2, (xs) => xs.splice(0, 0)), spliced(2, (xs) => xs.splice(3, 1)), spliced(2, (xs) => xs.splice(0, 1)),
    t(() => Object.freeze(view)), Object.isExtensible(view), Object.isSealed(viewWithProperty), Object.isFrozen(viewWithProperty));
  // A sealed array shortens past its holes and refuses only to delete an element it holds.
  // Freezing a byte view with elements fixes its other properties before it throws, and its
  // elements stay writable.
  function removeLast(values: any) { Reflect.deleteProperty(values, "3"); }
  const holed = (f: (xs: number[]) => unknown) => {
    const xs = [1, 2, 3, 4];
    delete xs[2];
    removeLast(xs);
    Object.seal(xs);
    return t(() => f(xs)) + "=" + xs.length + Object.keys(xs).join("");
  };
  const fixed: any = new Uint8Array(2);
  Object.defineProperty(fixed, "p", { value: 1, writable: true, configurable: true });
  const refused = t(() => Object.freeze(fixed));
  fixed[0] = 5;
  console.log("integrity-holes", holed((xs) => xs.splice(2, 2)), holed((xs) => xs.pop()), holed((xs) => xs.splice(1, 3)),
    refused, fixed[0], JSON.stringify(Object.getOwnPropertyDescriptor(fixed, "p")), Reflect.set(fixed, "p", 3),
    Reflect.deleteProperty(fixed, "p"), Object.isFrozen(fixed), Object.isSealed(fixed));
}
{
  // Only an error with a dynamic view can hold a getter or an own `toString`, which typed reads
  // and conversions then call; a data property that replaces an accessor is read-only.
  const plain = new Error("plain");
  const got = new Error("x");
  let seen = "";
  Object.defineProperty(got, "message", { get() { return "m:" + seen; }, set(v: string) { seen = v; } });
  got.message = "set";
  const named = new RangeError("r");
  Object.defineProperty(named, "name", { get() { return "N"; } });
  const own = new TypeError("t");
  (own as any).toString = () => "own";
  own.message = "m2";
  const restacked = new TypeError("s");
  Object.defineProperty(restacked, "stack", { value: "S" });
  class Named extends Error {
    get name(): string { return "Named"; }
  }
  const show = (e: Error) => e.name + "|" + e.message;
  console.log("error-accessors", plain.toString(), got.message, String(got), `${named}`, named.toString(), String(own),
    own.toString(), own.message, restacked.stack, JSON.stringify(Object.getOwnPropertyDescriptor(restacked, "stack")),
    String(new Named("n")), show(new Named("c")));
}
{
  // A subclass of Array constructs a dynamic array that holds the subclass prototype, and a
  // class defined in a block is the one its binding holds.
  class Stack extends Array<number> {
    peek() { return this[this.length - 1]; }
  }
  const stack = new Stack();
  stack.push(1, 2, 3);
  const seen: number[] = [];
  for (const x of stack) seen.push(x);
  class Sized extends Array<string> { constructor(n: number) { super(n); } }
  const sized = new Sized(2);
  class Failure extends Error {}
  const failure: unknown = new Failure("f");
  console.log("array-subclass", failure instanceof Failure, stack.peek(), stack.length, seen.join(), Array.isArray(stack), stack instanceof Stack,
    stack instanceof Array, JSON.stringify(stack), Object.getPrototypeOf(stack) === Stack.prototype, sized.length, 0 in sized,
    sized instanceof Sized);
}
{
  class Scalar extends Number {}
  const number = new Scalar(5);
  const flag = new Boolean(false);
  const boxed = Object("abc");
  const list = [1], values = [2];
  const assign = Object.assign;
  const direct: any = Object.assign(5, { list });
  const borrowed: any = assign(false, { values });
  direct.list[0] = undefined;
  borrowed.values[0] = undefined;
  console.log("assign-wrapper", typeof direct, direct.valueOf(), list[0], typeof borrowed, borrowed.valueOf(), values[0]);
  let inherited = false;
  try { Object.create(boxed).valueOf(); } catch (e) { inherited = e instanceof TypeError; }
  console.log("wrapper-slots", number.constructor === Scalar, number.valueOf(), flag.valueOf(), !!flag,
    Object.prototype.valueOf.call(flag) === flag, inherited, boxed[1], Reflect.ownKeys(boxed).join(),
    Reflect.deleteProperty(boxed, "0"), JSON.stringify([number, flag, boxed]));
}
{
  function Pair(this: any, x: number, y: number) { this.sum = x + y; }
  // @ts-expect-error An ordinary function with no declared construct signature.
  const pair = new Pair(...[2, 3]);
  class Target {}
  const text = Reflect.construct(String, ["abc"], Target);
  const error = Reflect.construct(TypeError, ["message"], Target);
  const original = Object.freeze({ x: 1 });
  class Derived extends Object {}
  const instance = new Derived(original);
  console.log("construction-prototype", pair.sum, text instanceof Target, text instanceof String, String.prototype.valueOf.call(text),
    error instanceof Target, error instanceof TypeError, error.message, Object.create(TypeError.prototype) instanceof TypeError,
    instance instanceof Derived, instance === original, Object.getPrototypeOf(original) === Object.prototype);
}
{
  // A caught value is what was thrown, such as an instance of a subclass of `Error` or of
  // another class, and writes and deletes change a caught error's own properties.
  class Coded extends Error { code = 7; }
  class Plain { n = 1; }
  const thrower = (k: number) => {
    if (k === 0) throw new Coded("k");
    if (k === 1) throw new RangeError("r", { cause: k });
    if (k === 2) throw new Plain();
    throw k;
  };
  for (const k of [0, 1, 2, 3]) {
    try { thrower(k); } catch (e) {
      console.log("caught", k, e instanceof Coded, e instanceof Plain, e instanceof Error, e instanceof RangeError);
    }
  }
  try { thrower(1); } catch (e) {
    const error = e as Error;
    error.message = "changed";
    delete error.cause;
    console.log("caught-writes", error.message, String(error), error.cause, "cause" in error);
  }
}
{
  // Under a key a write or a key test does not name, a frozen built-in member, a method of a
  // class value and a getter without a setter show as installed, as their values do.
  class Present {
    method(): number { return 1; }
    static make(): number { return 2; }
  }
  const presentKeys: string[] = ["toString", "join", "method", "make", "byteLength", "hasOwnProperty"];
  const presentPool: unknown[] = [JSON.parse("{}"), JSON.parse("[1]"), new Present(), Present, new Uint8Array(2)];
  for (const name of presentKeys) {
    console.log("present", name, presentPool.map((target) => name in (target as any)).join());
  }
  for (const name of presentKeys) {
    for (const target of presentPool) {
      try {
        (target as any)[name] = 7;
        console.log("present-write", name, Object.keys(target as any).join());
      } catch (error) {
        console.log("present-write", name, (error as Error).name);
      }
    }
  }
  console.log("present-delete", Reflect.deleteProperty(Array.prototype, presentKeys[1]), typeof (presentPool[3] as any).make);
}
{
  // A class definition evaluated in a function makes a class each time, which inherits from its
  // parent class.
  class LocalBase {
    n: number;
    constructor(n: number) { this.n = n; }
    hi(): string { return "base" + this.n; }
  }
  const makeLocal = (k: number) => class extends LocalBase { hi(): string { return super.hi() + ":" + k; } };
  const mixin = (Parent: any) => class extends Parent { name() { return super.name() + "+"; } static title = () => super.title() + "+"; };
  class Red { name() { return "red"; } static title() { return "Red"; } }
  class Blue { name() { return "blue"; } static title() { return "Blue"; } }
  const mixed = [mixin(Red), mixin(Blue), mixin(mixin(Red))];
  console.log("mixin", mixed.map((Mixed) => new Mixed().name() + Mixed.title()).join());
  function declareLocal() {
    class Declared extends LocalBase {}
    return Declared;
  }
  const First = makeLocal(1);
  const declared = new (declareLocal())(4);
  console.log("local-classes", new First(3).hi(), new (makeLocal(2))(5).hi(), declared.n, declared instanceof LocalBase,
    First === makeLocal(1), declareLocal() === declareLocal(), declareLocal().name);
}
{
  // A built-in parent makes the object of `super()` with the subclass's prototype, and an object
  // that another parent returns stays as it is, frozen or not. A write to the statics of a class
  // that extends a built-in finds the frozen member of the built-in's constructor.
  const kept = Object.freeze({ tag: 1 });
  const ReturnsKept: any = function () { return kept; };
  class FromKept extends ReturnsKept {}
  class Later extends Date { #delta = 4; adjusted() { return this.getTime() + this.#delta; } }
  const date = new Later(0);
  const map = new Map<string, number>();
  Object.defineProperty(map, "k", { value: 1 });
  console.log("native-receivers", date instanceof Date, date instanceof Later, date.adjusted(),
    (map as any).k, Reflect.ownKeys(map).join(), map.size);
  class Bytes extends Uint8Array {}
  class List extends Array<number> {}
  const made: any = new FromKept();
  let staticWrite = "ok";
  try {
    List.isArray = (value: unknown): value is unknown[] => false;
  } catch (error) {
    staticWrite = (error as Error).name;
  }
  console.log("super-results", made === kept, Object.getPrototypeOf(made) === Object.prototype,
    Object.getPrototypeOf(new Bytes(1)) === Bytes.prototype, staticWrite);
}
class NameHolder { #hidden = () => 1; get hidden() { return this.#hidden; } static Inner = class {}; }
let assignedLater: () => number;
assignedLater = function () { return 3; };
{
  // A function takes its `name` from where it stands: a binding, an assignment to a name, a key,
  // a field or a default names an anonymous one, also in a nested object, and one that a function returns
  // has none.
  const makeFunction = () => function () { return 1; };
  const makeClass = () => class {};
  const makeArrow = () => () => 2;
  const withDefault = (f = () => 1) => f;
  const asserted = (() => 4) as () => number;
  const keyed = { "k-1": () => 1, 7: () => 7, method: function () { return 2; }, outer: { inner: () => 5 } };
  const assign = () => {
    let assigned = () => 0;
    assigned = function () { return 3; };
    return assigned;
  };
  console.log("function-names", JSON.stringify([makeFunction().name, makeClass().name, makeArrow().name,
    makeArrow.name, withDefault().name, asserted.name, keyed["k-1"].name, keyed[7].name, keyed.method.name,
    keyed.outer.inner.name,
    new NameHolder().hidden.name, NameHolder.Inner.name, assign().name, assignedLater.name]), assignedLater());
}
{
  // The statics of a built-in constructor are installed where code holds the constructor: a
  // dynamic read finds them, key lists show them in Node's order, and a native error inherits
  // those of `Error` through its constructor's prototype, as `Uint8Array` does those of the
  // abstract `%TypedArray%`.
  const ArrayValue: any = Array;
  const NumberValue: any = Number;
  const RangeErrorValue: any = RangeError;
  const ObjectValue: any = Object;
  const target: any = JSON.parse('{"name":"Probe","message":"m"}');
  RangeErrorValue.captureStackTrace(target);
  target.name = "Renamed";
  const BytesValue: any = Uint8Array;
  const TypedArray: any = Object.getPrototypeOf(Uint8Array);
  let abstract = "constructed";
  try {
    new TypedArray();
  } catch (error) {
    abstract = (error as Error).message;
  }
  const grouped: any = ObjectValue.groupBy([1, 2, 3], (n: number) => (n % 2 ? "odd" : "even"));
  console.log("constructor-statics", ArrayValue.from([1, 2], (n: number) => n * 2).join(), ArrayValue.of(3, 4).length,
    Object.getOwnPropertyNames(Number).join(), NumberValue.isNaN("x"), NumberValue.parseInt("ff", 16),
    Object.getPrototypeOf(RangeError) === Error, RangeErrorValue.isError(new RangeError("r")), target.stack.split("\n")[0],
    JSON.stringify(Object.getOwnPropertyDescriptor(Number, "EPSILON")), abstract, BytesValue.from([1, 300]).join(),
    JSON.stringify(grouped), Object.getPrototypeOf(grouped) === null, ObjectValue.fromEntries([["a", 1]]).a);
}
class SidedShape { #sides = 0; constructor(sides: number) { this.#sides = sides; } sides(): number { return this.#sides; } }
{
  // A definition in a function makes a class each time it runs: `instanceof` tests the
  // prototype of the class a value holds, the class holds its static fields and runs its static
  // blocks, and private fields are read through subclasses and dynamic instances alike.
  function define(count: number) {
    class Polygon extends SidedShape {
      static made = count;
      static doubled = Polygon.made * 2;
      static { Polygon.made += 100; }
      corner = count;
      static next(): number { return ++Polygon.made; }
      total(): number { return this.sides() + this.corner; }
    }
    return Polygon;
  }
  class Module { static { (this as any).ran = true; } }
  const Triangle = define(3);
  const Square = define(4);
  const triangle = new Triangle(3);
  const held: any = new Triangle(3);
  const notClasses: string[] = [];
  for (const right of [3, null, {}]) {
    try {
      console.log(triangle instanceof (right as any));
    } catch (error) {
      notClasses.push((error as Error).message);
    }
  }
  let foreign = "";
  try {
    SidedShape.prototype.sides.call({});
  } catch (error) {
    foreign = (error as Error).message;
  }
  console.log("evaluated-classes", triangle instanceof Triangle, triangle instanceof Square, triangle instanceof define(3),
    triangle instanceof SidedShape, notClasses.join(), Triangle.next(), Square.made, Triangle.doubled,
    Object.keys(Triangle).join(), triangle.total(), held.total(), foreign, Object.getOwnPropertyNames(Module).join());
}
class Sealed {
  #s = 5;
  static has(o: any): boolean { return #s in o; }
  static owns(o: Sealed): boolean { return #s in o; }
  static read(o: any): number { return o.#s; }
  static write(o: any, f: () => number): void { o.#s = f(); }
  bump(): number { return ++this.#s; }
}
class Unsealed extends Sealed { #t = 2; }
class Ordered {
  before = #later in this;
  #later = 7;
  after = #later in this;
  static #own = 1;
  static owns(o: any): boolean { return #own in o; }
}
class Inherits extends Ordered {}
{
  // A private name is no property: reflection lists none, and a frozen instance still writes
  // it. `#name in` and a read test an object's own private names: a field's once its
  // initializer has run, and a static one only on its class. A write computes its value first.
  const sealed: any = new Unsealed();
  Object.freeze(sealed);
  const failures: string[] = [];
  for (const other of [5, null, {}]) {
    try { Sealed.has(other); } catch (error) { failures.push((error as Error).message); }
    try { Sealed.read(other); } catch (error) { failures.push((error as Error).message); }
  }
  let computed = 0;
  try { Sealed.write(JSON.parse("{}"), () => ++computed); } catch (error) { failures.push((error as Error).name + computed); }
  const ordered = new Ordered();
  console.log("private-names", sealed.bump(), Sealed.has(sealed), Sealed.owns(new Unsealed()),
    Sealed.has(Object.create(sealed)), Object.getOwnPropertyNames(sealed).length, Reflect.ownKeys(new Sealed()).length,
    JSON.stringify(sealed), ordered.before, ordered.after, Ordered.owns(Ordered), Ordered.owns(Inherits),
    Ordered.owns(ordered), failures.join("|"));
}
class PrivateRecord {
  clear() {
    const saved = this.#box;
    return [Reflect.deleteProperty(saved, "a"), this.#box.a];
  }
  #box = { a: 1 };
  static #boxOnClass = { a: 2 };
  static clear() {
    const saved = this.#boxOnClass;
    return [Reflect.deleteProperty(saved, "a"), PrivateRecord.#boxOnClass.a];
  }
}
class RootRecord {
  static box = { a: 3 };
  static clear() { return Reflect.deleteProperty(this.box, "a"); }
}
class ChildRecord extends RootRecord {
  static box = { a: 4 };
}
{
  const clear = RootRecord.clear;
  console.log("private-records", JSON.stringify(new PrivateRecord().clear()), JSON.stringify(PrivateRecord.clear()),
    clear.call(ChildRecord), RootRecord.box.a, ChildRecord.box.a);
}
class Reuse {
  constructor(target: any) { return target; }
}
{
  let calls = 0;
  class Stamp extends Reuse {
    #value = ++calls;
    static has(o: any) { return #value in o; }
    static bump(o: any) { return ++o.#value; }
  }
  class Capture extends Reuse {
    constructor(target: any) {
      const read = () => this;
      try { read(); } catch (e) { console.log("before-super", e instanceof ReferenceError); }
      super(target);
      console.log("after-super", read() === target);
    }
  }
  const target = Object.freeze({});
  new Capture(target);
  const stamped = new Stamp(target);
  let duplicate = false;
  try { new Stamp(target); } catch (e) { duplicate = e instanceof TypeError; }
  console.log("private-install", stamped === target, Stamp.has(target), Stamp.has(Object.create(target)),
    Reflect.ownKeys(target).length, duplicate, calls, Stamp.bump(target));
  const types = [Stamp, Capture, 3];
  console.log("mixed-class-values", types[0] === Stamp, types[1] === Capture, types[2]);
}
function makeVault() {
  return class {
    #x = 7;
    #read() { return this.#x; }
    has(o: any) { return #x in o; }
    read(o: any) { return o.#x; }
    get method() { return this.#read; }
    get #value() { return this.#read(); }
    set #value(n: number) { this.#x = n; }
    increment() { return this.#value++; }
  };
}
{
  const A = makeVault(), B = makeVault();
  const a = new A(), other = new A(), b = new B();
  Object.freeze(a);
  let denied = false;
  try { a.read(b); } catch (e) { denied = e instanceof TypeError; }
  console.log("private-evaluation", a.has(other), a.has(b), a.read(other), denied, a.method === other.method,
    a.method === b.method, a.increment(), a.read(a), Reflect.ownKeys(a).length, Object.hasOwn(A.prototype, "#read"));
}
{
  const bytes = new Uint8Array([1, 2]), table = new Map([["a", 1]]), moment = new Date(5), pattern = /a/;
  const view = new DataView(new ArrayBuffer(4)), pair: [number, string] = [1, "a"];
  const clear = () => table.clear();
  const members = () => [bytes.length, bytes.join("-"), table.size, table.get("a"), moment.getTime(), pattern.test("a"),
    pattern.source, view.byteLength, view.getInt8(0), clear()].join(" ");
  const kinds = () => [bytes instanceof Uint8Array, bytes instanceof Object, table instanceof Map, moment instanceof Date,
    pattern instanceof RegExp, view instanceof DataView, pair instanceof Array].join(" ");
  console.log("builtin-members", members(), kinds());
  const objects: any = { bytes, table, moment, pattern, view, pair };
  for (const [object, name] of [["bytes", "length"], ["table", "size"], ["pattern", "source"], ["view", "byteLength"]])
    Object.defineProperty(objects[object!], name!, { value: name });
  const results: Record<string, string | number | boolean> = { join: "own", get: 7, getTime: 8, test: false, getInt8: 9, clear: "kept" };
  for (const [object, name] of [["bytes", "join"], ["table", "get"], ["moment", "getTime"], ["pattern", "test"], ["view", "getInt8"], ["table", "clear"]])
    Object.defineProperty(objects[object!], name!, { value: () => results[name!] });
  console.log("hidden-members", members(), kinds());
  for (const object of Object.values(objects)) Object.setPrototypeOf(object, null);
  console.log("replaced-prototypes", members(), kinds());
}
{
  const first = Number("1") === 1;
  const set = first ? new Set<number>([1]) : new Set<string>(["b"]);
  const numbers = first ? new Uint8Array([3]) : new Uint16Array([4]);
  const members = () => [(set as Set<any>).has(1), set instanceof Set, numbers.join("-"), numbers.length].join(" ");
  console.log("builtin-union-members", members());
  Object.defineProperty(numbers, "join", { value: () => "own" });
  Object.setPrototypeOf(set, { has: () => "inherited" });
  console.log("hidden-union-members", members());
}
{
  const log: string[] = [];
  const observed = (): any => {
    const target: any = function () {}.bind(null);
    Object.defineProperty(target, "prototype", { get() { log.push("prototype"); return null; } });
    return target;
  };
  const input: any = { toString() { log.push("toString"); return "2"; }, valueOf() { log.push("valueOf"); return 2; } };
  const runs: [string, any, any[]][] = [
    ["promise", Promise, [(resolve: any) => { log.push("executor"); resolve(1); }]], ["promise-invalid", Promise, [1]],
    ["error", TypeError, [input]], ["number", Number, [input]], ["string", String, [input]], ["date", Date, [input]],
    ["array", Array, [-1]], ["buffer", ArrayBuffer, [input]], ["bytes", Uint8Array, [input]], ["bytes-length", Uint8Array, [-1]], ["weak", WeakRef, [1]],
  ];
  for (const [name, constructor, args] of runs) {
    log.length = 0;
    let end = "made";
    try { Reflect.construct(constructor, args, observed()); } catch (error) { end = (error as Error).name; }
    console.log("construct-order", name, log.join(), end);
  }
  console.log("error-message", new TypeError(input).message, new Error(input, { cause: 1 }).message);
  const plain = new Uint8Array(2);
  const readOnly: string[] = [];
  const sizeKey: string = JSON.parse('"size"');
  const table: any = new Map([["a", 1]]);
  for (const write of [() => { (plain as any).byteLength = 7; }, () => { table[sizeKey] = 7; }, () => { table.tag = 7; }]) {
    try { write(); readOnly.push("written"); } catch (error) { readOnly.push((error as Error).name); }
  }
  console.log("getter-only members", readOnly.join(), Object.keys(plain).join(), table.size, table.tag);
}
// A module, so the oracle runs it in strict mode, as every compiled program runs.
export {};

{
  class Meter { n = 1; constructor() { this.add = this.add.bind(this); } add(by: number): number { this.n += by; return this.n; } read(): number { return this.n; } }
  class Loud extends Meter { read(): number { return super.read() + 100; } }
  class Box<T> { v: T; constructor(v: T) { this.v = v; } get(): T { return this.v; } }
  const meter = new Meter(), plain = new Meter(), loud: Meter = new Loud(), face: { read(): number } = new Meter();
  const add = meter.add;
  const sum = [1, 2].map(add).join();
  meter.read = () => 7;
  face.read = () => 8;
  loud.read = function () { return this.n + 50; };
  const boxes: any[] = [new Box(3), new Box("three")], box = new Box(1);
  box.get = () => 4;
  console.log("replaced-methods", sum, meter.read(), plain.read(), loud.read(), new Loud().read(), face.read(),
    boxes.map((b) => b.get()).join(), box.get() * 2);
}

{
  class Signal {
    send() {}
    get level() {
      return 1;
    }
  }
  const has = (value: object, names: string[]) => [names[0] in value, "send" in value, "level" in value].join();
  console.log("tested-members", has(new Signal(), ["level"]), has({ send() {} }, ["send"]), "send" in Signal);
}

{
  const box: any = { n: 1 };
  box.__defineGetter__("next", function (this: any) { return this.n + 1; });
  box.__defineSetter__("next", function (this: any, value: number) { this.n = value; });
  const child = Object.create(box);
  child.next = 4;
  console.log("legacy-accessors", child.next, box.next, Object.keys(box).join(), child.__lookupGetter__("next").call({ n: 8 }),
    typeof child.__lookupSetter__("next"), child.__lookupGetter__("n"));
  const failing: any = { toString() { throw new RangeError("key"); } };
  try { box.__defineGetter__(failing, () => 1); } catch (error) { console.log("legacy-accessor-key", String(error)); }
}
