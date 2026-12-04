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

class ByteView extends Uint8Array { first() { return this[0]; } }
class NestedView extends ByteView {}
const ReturnBytes: any = function(bytes: Uint8Array) { return bytes; };
class ExplicitResult extends ReturnBytes { constructor(bytes: Uint8Array) { super(bytes); } }
class DerivedObject extends Object {}
const bytes = new Uint8Array([17]);
const nested = new NestedView(bytes);
const returned = new ExplicitResult(bytes);
const distinct = new DerivedObject(bytes);
console.log(nested.first(), nested instanceof ByteView, nested instanceof Uint8Array,
    Object.getPrototypeOf(nested) === NestedView.prototype);
console.log(returned === bytes, returned instanceof ExplicitResult,
    Object.getPrototypeOf(bytes) === Uint8Array.prototype, distinct !== bytes, distinct instanceof DerivedObject);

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
