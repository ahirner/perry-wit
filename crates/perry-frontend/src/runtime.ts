// Operations whose ECMAScript definitions call guest functions: getters, `toJSON`, `toString`,
// `valueOf` and `Symbol.toPrimitive` methods, and JSON.stringify replacers. Once a program has a
// function value, generated code calls the exported functions with dynamic values wherever it
// would run these operations; the Rust runtime cannot call guest code.
//
// In this module, `String`, unary `+`, `JSON.stringify`, `Object.defineProperty`,
// `Object.defineProperties`, `Object.create` and `Object.assign` are the native operations,
// which call no guest code. Guest functions are called with `Reflect.apply`, which reads no
// `call` property. Nothing runs at the top level, so a program that does not call this module
// compiles none of it.
//
// Parameters and object locals are `unknown`, which this compiler types as a dynamic value, so
// each function has one instance whatever its callers pass. Only perry-wit compiles this module,
// and it allows member access on such values.

import { isUint8Array } from "node:util/types";

/** Whether `value` is an object, as ECMAScript's Type(value) is Object. */
function isObject(value: unknown): boolean {
  return (typeof value === "object" && value !== null) || typeof value === "function";
}

/** Whether `object` has an own enumerable property `key`, as [[GetOwnProperty]] reports it now. */
function enumerable(object: unknown, key: unknown): boolean {
  return Object.prototype.propertyIsEnumerable.call(object, key);
}

/**
 * ToPrimitive of `value` with `hint`: "default", "number" or "string". A string hint, as the
 * module's own calls pass, shares their instance of `primitive`.
 */
export function toPrimitive(value: unknown, hint: unknown): any {
  return primitive(value, String(hint), []);
}

/** ToPrimitive, while the arrays of `joining` are being joined. */
function primitive(value: unknown, hint: unknown, joining: unknown[]): any {
  if (!isObject(value)) {
    return value;
  }
  const exotic: any = value[Symbol.toPrimitive];
  if (exotic !== undefined && exotic !== null) {
    const result: any = Reflect.apply(exotic, value, [hint]);
    if (isObject(result)) {
      throw new TypeError("Cannot convert object to primitive value");
    }
    return result;
  }
  // Date.prototype[Symbol.toPrimitive] converts with the string hint unless asked for a number.
  const string = hint === "string" || (hint === "default" && value instanceof Date);
  for (let i = 0; i < 2; i++) {
    const method: any = value[(i === 0) === string ? "toString" : "valueOf"];
    if (typeof method === "function") {
      const result: any =
        method === Array.prototype.toString
          ? arrayString(value, joining)
          : Reflect.apply(method, value, []);
      if (!isObject(result)) {
        return result;
      }
    }
  }
  throw new TypeError("Cannot convert object to primitive value");
}

/** ToString of `value`, while the arrays of `joining` are being joined. */
function text(value: unknown, joining: unknown[]): string {
  return "" + primitive(value, "string", joining);
}

/** Array.prototype.toString of `value`, which calls its `join` method. */
function arrayString(value: unknown, joining: unknown[]): any {
  const join: any = value.join;
  if (join === Array.prototype.join) {
    return joined(value, undefined, joining);
  }
  return Reflect.apply(
    typeof join === "function" ? join : Object.prototype.toString,
    value,
    [],
  );
}

/** Array.prototype.join of `array` with `separator`. */
export function join(array: unknown, separator: unknown): string {
  return joined(array, separator, []);
}

/** Array.prototype.join. An array that `joining` holds, a cycle, joins to the empty string. */
function joined(array: unknown, separator: unknown, joining: unknown[]): string {
  if (joining.indexOf(array) >= 0) {
    return "";
  }
  const length = lengthOf(array);
  const between = separator === undefined ? "," : text(separator, joining);
  joining.push(array);
  let result = "";
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += between;
    }
    const element: any = array[i];
    if (element !== undefined && element !== null) {
      result += text(element, joining);
    }
  }
  joining.pop();
  return result;
}

/** ToNumber of `value`, which rejects a BigInt. */
function toNumber(value: unknown): number {
  return +primitive(value, "number", []);
}

/** LengthOfArrayLike of `value`: its `length` as an integer, 0 if not positive. */
function lengthOf(value: unknown): number {
  const length = Math.trunc(toNumber(value.length));
  return length > 0 ? length : 0;
}

/** Open an iterator by calling `method` on `source` and snapshotting its `next`. */
function openWithMethod(source: unknown, method: unknown): any {
  const iterator: any = Reflect.apply(method, source, []);
  if (!isObject(iterator)) {
    throw new TypeError("Result of the Symbol.iterator method is not an object");
  }
  const state: unknown = Object.create(null);
  state.i = iterator;
  state.n = iterator.next;
  state.l = -1;
  return state;
}

/**
 * Open a dynamic iterable (or array-like when `arrayLike` is true). Reads `Symbol.iterator` once;
 * a present method opens the iterator protocol, while a nullish method snapshots `length` in
 * array-like mode or throws `TypeError`.
 */
export function openIterator(source: unknown, arrayLike: unknown): any {
  const method: any = source[Symbol.iterator];
  if (method !== undefined && method !== null) {
    return openWithMethod(source, method);
  }
  if (arrayLike) {
    return arrayLikeState(source);
  }
  throw new TypeError("value is not iterable");
}

/** The iterator state of the array-like `source`, which reads its length. */
function arrayLikeState(source: unknown): any {
  const state: unknown = Object.create(null);
  state.i = source;
  state.l = lengthOf(source);
  return state;
}

/**
 * Advance an iterator state from `openIterator`, storing the yielded value in `state.v` and
 * returning `position`, or `Infinity` once exhausted.
 */
export function stepIterator(state: unknown, position: unknown): number {
  if (state.l < 0) {
    const step: any = Reflect.apply(state.n, state.i, []);
    if (!isObject(step)) {
      throw new TypeError("Iterator result " + text(step, []) + " is not an object");
    }
    if (step.done) {
      return Infinity;
    }
    state.v = step;
    return +position;
  }
  const i = +position;
  if (i >= state.l) {
    return Infinity;
  }
  state.v = state.i[i];
  return i;
}

/** Read the current element from a dynamic iterator state (honoring step.value getters lazily). */
export function iteratorValue(state: unknown): unknown {
  return state.l < 0 ? state.v.value : state.v;
}

/** Close a dynamic iterator on early exit (`break`/`return`/`throw`), per IteratorClose. */
export function closeIterator(state: unknown, abrupt: unknown): number {
  if (state.l < 0) {
    if (abrupt) {
      try {
        const close: any = state.i.return;
        if (close !== undefined && close !== null) {
          Reflect.apply(close, state.i, []);
        }
      } catch {}
    } else {
      const close: any = state.i.return;
      if (close !== undefined && close !== null) {
        const result: any = Reflect.apply(close, state.i, []);
        if (!isObject(result)) {
          throw new TypeError("Iterator result " + text(result, []) + " is not an object");
        }
      }
    }
  }
  return 0;
}

/** `value` if it is a `Uint8Array` by its internal brand, whatever its prototype. */
function asUint8Array(value: unknown): Uint8Array | undefined {
  return isUint8Array(value) ? (value as any) : undefined;
}

/** Compute array/typed-array iterator length through getters (or -1 if exhausted). */
export function arrayIterLength(source: unknown): number {
  if (source === undefined || source === null) {
    return -1;
  }
  const bytes = asUint8Array(source);
  if (bytes !== undefined) {
    return bytes.length;
  }
  return lengthOf(source);
}

/** Build an array/typed-array iterator result object, reading elements through getters. */
export function arrayIterValue(source: unknown, encoded: unknown): any {
  const code = +encoded;
  if (code < 0) {
    return { value: undefined, done: true };
  }
  const i = Math.trunc(code / 4);
  const k = code % 4;
  const val: any = k === 1 ? i : k === 2 ? [i, source[i]] : source[i];
  return { value: val, done: false };
}

/** Read `Symbol.toStringTag` through ordinary property access (honoring getters). */
export function toStringTag(value: unknown): any {
  if (!isObject(value)) {
    return undefined;
  }
  const tag: any = value[Symbol.toStringTag];
  return typeof tag === "string" ? "[object " + tag + "]" : undefined;
}

/**
 * `new Uint8Array(source, offset, length)`. The native constructor takes a byte view, a buffer
 * or a length; another object's values make the view as %TypedArray%.from reads them.
 */
export function bytes(source: unknown, offset: unknown, length: unknown): Uint8Array {
  if (!isObject(source) || asUint8Array(source) !== undefined || source instanceof ArrayBuffer) {
    return new Uint8Array(source, offset, length);
  }
  return bytesOf(source, undefined, undefined);
}

/**
 * The arguments that `Reflect.apply` and `Function.prototype.apply` pass to `target`: a
 * `target` that is not callable throws before `list` is read, as the dispatcher would throw;
 * then CreateListFromArrayLike of `list`, read through the length and element getters.
 */
export function argumentList(target: unknown, list: unknown): unknown[] {
  if (typeof target !== "function") {
    throw new TypeError("callee is not a function");
  }
  if (!isObject(list)) {
    throw new TypeError("CreateListFromArrayLike called on non-object");
  }
  const count = lengthOf(list);
  if (count >= 4294967296) {
    throw new RangeError("Invalid array length");
  }
  const result: unknown[] = [];
  for (let i = 0; i < count; i++) {
    result.push(list[i]);
  }
  return result;
}

/** ToPropertyKey of `key`. */
export function propertyKey(key: unknown): any {
  const value: any = primitive(key, "string", []);
  return typeof value === "symbol" ? value : "" + value;
}

/**
 * The fields of `attributes` that ToPropertyDescriptor reads, in its order, as a plain object.
 * A getter or setter that is not a function ends the reading, as Node's check does there; the
 * native definition then raises the same error. So does a mix of accessor and data fields, for
 * which the native definition reads `attributes` itself, since its error names the object.
 */
export function descriptor(attributes: unknown): any {
  if (!isObject(attributes)) {
    return attributes;
  }
  const fields: unknown = {};
  if ("enumerable" in attributes) {
    fields.enumerable = !!attributes.enumerable;
  }
  if ("configurable" in attributes) {
    fields.configurable = !!attributes.configurable;
  }
  if ("value" in attributes) {
    fields.value = attributes.value;
  }
  if ("writable" in attributes) {
    fields.writable = !!attributes.writable;
  }
  if ("get" in attributes) {
    const get: any = attributes.get;
    fields.get = get;
    if (get !== undefined && typeof get !== "function") {
      return fields;
    }
  }
  if ("set" in attributes) {
    fields.set = attributes.set;
  }
  if (("get" in fields || "set" in fields) && ("value" in fields || "writable" in fields)) {
    return attributes;
  }
  return fields;
}

/** Object.defineProperty. */
export function defineProperty(target: unknown, key: unknown, attributes: unknown): any {
  if (!isObject(target)) {
    return Object.defineProperty(target, key, attributes);
  }
  const name: any = propertyKey(key);
  return Object.defineProperty(target, name, descriptor(attributes));
}

/**
 * Object.defineProperties. Each own property of `properties` that is enumerable when it is
 * reached is read and checked, on a new dynamic object, before the first definition.
 */
export function defineProperties(target: unknown, properties: unknown): any {
  if (!isObject(target) || !isObject(properties)) {
    return Object.defineProperties(target, properties);
  }
  const keys: any = Reflect.ownKeys(properties);
  const names: any[] = [];
  const fields: any[] = [];
  for (let i = 0; i < keys.length; i++) {
    const key: any = keys[i];
    if (enumerable(properties, key)) {
      const read: any = descriptor(properties[key]);
      Object.defineProperty({}, key, read);
      names.push(key);
      fields.push(read);
    }
  }
  for (let i = 0; i < names.length; i++) {
    Object.defineProperty(target, names[i], fields[i]);
  }
  return target;
}

/**
 * The getters and setters that `node --frozen-intrinsics` puts in place of the configurable data
 * properties of the built-in prototypes, which `members` lists as prototype, key and value: a
 * list of prototype, key, getter and setter. Called on another object, a setter assigns its own
 * property or defines one, so an assignment of an inherited built-in member succeeds.
 */
export function overrides(members: any): unknown[] {
  const result: unknown[] = [];
  for (let i = 0; i + 2 < members.length; i += 3) {
    override(members[i], members[i + 1], members[i + 2], result);
  }
  return result;
}

/** Appends the getter and setter that replace the property `key` of `holder`, `value`. */
function override(holder: any, key: any, value: unknown, result: unknown[]): void {
  const getter: any = function getter() {
    return value;
  };
  const setter: any = function setter(this: any, next: unknown) {
    if (this === holder || Object.hasOwn(this, key)) {
      this[key] = next;
    } else {
      Object.defineProperty(this, key, {
        value: next,
        writable: true,
        enumerable: true,
        configurable: true,
      });
    }
  };
  result.push(holder, key, getter, setter);
}

/** Error.prototype.toString, whose reads of `name` and `message` call getters. */
export function errorToString(error: unknown): string {
  if (!isObject(error)) {
    throw new TypeError("Error.prototype.toString requires that 'this' be an Object");
  }
  const name: any = error.name;
  const head = name === undefined ? "Error" : text(name, []);
  const message: any = error.message;
  const tail = message === undefined ? "" : text(message, []);
  if (head === "") {
    return tail;
  }
  return tail === "" ? head : head + ": " + tail;
}

/**
 * The getter and setter of an error's own `stack` accessor, which every error shares. As in V8
 * they are anonymous methods; on an object that is not an error the getter returns undefined
 * and the setter does nothing.
 */
export function stackAccessors(): unknown[] {
  const getter: any = {
    ""(this: any): unknown {
      return this instanceof Error ? this.stack : undefined;
    },
  };
  const setter: any = {
    ""(this: any, value: unknown): void {
      if (this instanceof Error) {
        this.stack = value;
      }
    },
  };
  const result: unknown[] = [];
  result.push(getter[""], setter[""]);
  return result;
}

/** Object.create. */
export function create(prototype: unknown, properties: unknown): any {
  const object: any = Object.create(prototype);
  return properties === undefined ? object : defineProperties(object, properties);
}

/**
 * Object.assign of `sources`, an array: each own property that is enumerable when it is
 * reached, symbols after strings, read through its getter and written through the target's
 * setter. A string's own enumerable properties are its indices; other primitives have none.
 */
export function assign(target: unknown, sources: unknown): any {
  if (target === undefined || target === null) {
    throw new TypeError("Cannot convert undefined or null to object");
  }
  for (let i = 0; i < sources.length; i++) {
    const source: any = sources[i];
    if (typeof source === "string") {
      for (let k = 0; k < source.length; k++) {
        target["" + k] = source[k];
      }
    } else if (isObject(source)) {
      const keys: any = Reflect.ownKeys(source);
      for (let k = 0; k < keys.length; k++) {
        const key: any = keys[k];
        if (enumerable(source, key)) {
          target[key] = source[key];
        }
      }
    }
  }
  return target;
}

/**
 * JSON.stringify of `value` with `replacer`, a function or a property list. This module calls
 * the getters, `toJSON` methods and the replacer in Node's order and writes objects and arrays;
 * the native serializer writes primitives.
 */
export function stringify(value: unknown, replacer: unknown): string | undefined {
  const holder: unknown = {};
  holder[""] = value;
  const keys: any = typeof replacer === "function" ? undefined : propertyList(replacer);
  return serialized(holder, "", value, replacer, keys, []);
}

/** The property list of a replacer array: its strings and numbers as strings, once each. */
function propertyList(replacer: unknown): any {
  if (!Array.isArray(replacer)) {
    return undefined;
  }
  const keys: string[] = [];
  const length: number = replacer.length;
  for (let i = 0; i < length; i++) {
    const item: any = replacer[i];
    if (typeof item === "string" || typeof item === "number") {
      const key = "" + item;
      if (keys.indexOf(key) < 0) {
        keys.push(key);
      }
    }
  }
  return keys;
}

/**
 * SerializeJSONProperty of member `key` of `holder`, whose value is `value`: its JSON text, or
 * undefined for a member that is left out. `open` holds the objects being serialized; one of
 * them again is a cycle, and more than 128 exceed the stack, as in the native serializer.
 */
function serialized(
  holder: unknown,
  key: unknown,
  value: unknown,
  replacer: unknown,
  keys: unknown,
  open: unknown[],
): string | undefined {
  if (isObject(value)) {
    const toJSON: any = value.toJSON;
    if (typeof toJSON === "function") {
      value = Reflect.apply(toJSON, value, [key]);
    }
  }
  if (typeof replacer === "function") {
    value = Reflect.apply(replacer, holder, [key, value]);
  }
  if (value === undefined || typeof value === "function" || typeof value === "symbol") {
    return undefined;
  }
  if (!isObject(value)) {
    return JSON.stringify(value);
  }
  if (open.indexOf(value) >= 0) {
    throw new TypeError("Converting circular structure to JSON");
  }
  if (open.length === 128) {
    throw new RangeError("Maximum call stack size exceeded");
  }
  open.push(value);
  const parts: string[] = [];
  let result: string;
  if (Array.isArray(value)) {
    const length: number = value.length;
    for (let i = 0; i < length; i++) {
      const member = serialized(value, "" + i, value[i], replacer, keys, open);
      parts.push(member === undefined ? "null" : member);
    }
    result = "[" + parts.join(",") + "]";
  } else {
    const names: any = keys === undefined ? Object.keys(value) : keys;
    for (let i = 0; i < names.length; i++) {
      const name: any = names[i];
      const member = serialized(value, name, value[name], replacer, keys, open);
      if (member !== undefined) {
        parts.push(JSON.stringify(name) + ":" + member);
      }
    }
    result = "{" + parts.join(",") + "}";
  }
  open.pop();
  return result;
}

/** V8's text of `value` in a message: an object's tag, a primitive as `String` gives it. */
function shown(value: unknown): string {
  return isObject(value) ? Reflect.apply(Object.prototype.toString, value, []) : String(value);
}

/**
 * The values of the iterator `state`, each with its index passed through `callback` called on
 * `self`. With `groups`, each value joins the group under the property key `callback` returns;
 * without, the result lists what `callback` returns. A throwing `callback` closes the iterator.
 */
function collect(state: any, callback: unknown, self: unknown, groups: unknown): unknown[] {
  const result: unknown[] = [];
  for (let k = 0; stepIterator(state, k) !== Infinity; k++) {
    const value = iteratorValue(state);
    if (callback === undefined) {
      result.push(value);
      continue;
    }
    let output: unknown;
    try {
      output = Reflect.apply(callback, self, [value, k]);
      if (groups !== undefined) {
        output = propertyKey(output);
      }
    } catch (error) {
      closeIterator(state, true);
      throw error;
    }
    if (groups === undefined) {
      result.push(output);
    } else if (Object.hasOwn(groups, output)) {
      groups[output].push(value);
    } else {
      groups[output] = [value];
    }
  }
  return result;
}

/** The checks of Array.from and %TypedArray%.from on `map` and `items` before either is read. */
function checkFrom(map: unknown, items: unknown): void {
  if (map !== undefined && typeof map !== "function") {
    const kind = typeof map;
    const display = kind === "string" ? '"' + map + '"' : text(map, []);
    throw new TypeError(kind + (isObject(map) || kind === "symbol" ? "" : " " + display) + " is not a function");
  }
  if (items === undefined || items === null) {
    const display = items === null ? "object null" : "undefined";
    throw new TypeError(display + " is not iterable (cannot read property Symbol(Symbol.iterator))");
  }
}

/**
 * `result`, which a constructor made, with each value of the iterator `state` passed through
 * `map` on `self` and defined at its index before the next is read, then `length` set, as
 * Array.from and Array.of do. A failing `map` or definition closes the iterator.
 */
function defined(result: any, state: any, map: unknown, self: unknown): unknown {
  let k = 0;
  for (; stepIterator(state, k) !== Infinity; k++) {
    const value = iteratorValue(state);
    try {
      const output = map === undefined ? value : Reflect.apply(map, self, [value, k]);
      Object.defineProperty(result, k, { value: output, writable: true, enumerable: true, configurable: true });
    } catch (error) {
      closeIterator(state, true);
      throw error;
    }
  }
  result.length = k;
  return result;
}

/**
 * Array.from of `items` on `receiver`, which `constructor` tells is a constructor. Another
 * constructor than Array makes the result before the values are read: with no argument for an
 * iterable, with the length for an array-like.
 */
export function arrayFrom(receiver: unknown, constructor: unknown, items: unknown, map: unknown, self: unknown): unknown {
  checkFrom(map, items);
  if (!constructor || receiver === Array) {
    return collect(openIterator(items, true), map, self, undefined);
  }
  const method: any = items[Symbol.iterator];
  if (method === undefined || method === null) {
    const state = arrayLikeState(items);
    return defined(new receiver(state.l), state, map, self);
  }
  const result: any = new receiver();
  return defined(result, openWithMethod(items, method), map, self);
}

/** Array.of on `receiver`, which `constructor` tells is a constructor, its arguments in `items`. */
export function arrayOf(receiver: unknown, constructor: unknown, items: unknown): unknown {
  if (!constructor || receiver === Array) {
    return items;
  }
  return defined(new receiver(items.length), arrayLikeState(items), undefined, undefined);
}

/** The check of %TypedArray%.from and %TypedArray%.of that `receiver` is a constructor. */
function bytesReceiver(receiver: unknown, constructor: unknown): void {
  if (!constructor) {
    throw new TypeError((isObject(receiver) ? "#<Object>" : text(receiver, [])) + " is not a constructor");
  }
}

/**
 * The byte view of at least `length` elements that the constructor `receiver` of `name` makes,
 * checked by its internal length, which no own `length` property changes.
 */
function madeBytes(receiver: any, name: string, length: number): any {
  const result: any = new receiver(length);
  const view = asUint8Array(result);
  if (view === undefined) {
    throw new TypeError("Method " + name + " called on incompatible receiver " + shown(result));
  }
  if (view.length < length) {
    throw new TypeError("Derived TypedArray constructor created an array which was too small");
  }
  return result;
}

/**
 * The values of `source` as %TypedArray%.from reads them: an iterable's, all read before the
 * view is made, or `source` itself, an array-like whose elements are read as they are written.
 */
function sourceValues(source: unknown): any {
  const method: any = source[Symbol.iterator];
  if (method === undefined || method === null) {
    return source;
  }
  const state: any = openWithMethod(source, method);
  const values: unknown[] = [];
  while (stepIterator(state, 0) !== Infinity) {
    values.push(state.v.value);
  }
  return values;
}

/** `result` with `length` values of `values` written in turn, each passed through `map` on `self`. */
function written(result: any, values: any, length: number, map: unknown, self: unknown): any {
  for (let k = 0; k < length; k++) {
    result[k] = toNumber(map === undefined ? values[k] : Reflect.apply(map, self, [values[k], k]));
  }
  return result;
}

/** The Uint8Array of the values of `source`, each passed through `map` called on `self`. */
function bytesOf(source: unknown, map: unknown, self: unknown): Uint8Array {
  const values = sourceValues(source);
  const length = lengthOf(values);
  return written(new Uint8Array(length), values, length, map, self);
}

/** `Uint8Array.from` of `source`, each value passed through `map` called on `self`. */
export function bytesFrom(source: unknown, map: unknown, self: unknown): Uint8Array {
  checkFrom(map, source);
  return bytesOf(source, map, self);
}

/**
 * %TypedArray%.from of `source` on `receiver`, which `constructor` tells is a constructor, each
 * value passed through `map` on `self`.
 */
export function typedArrayFrom(receiver: unknown, constructor: unknown, source: unknown, map: unknown, self: unknown): unknown {
  bytesReceiver(receiver, constructor);
  checkFrom(map, source);
  const values = sourceValues(source);
  const length = lengthOf(values);
  return written(madeBytes(receiver, "%TypedArray%.from", length), values, length, map, self);
}

/** %TypedArray%.of on `receiver`, which `constructor` tells is a constructor, its arguments in `items`. */
export function typedArrayOf(receiver: unknown, constructor: unknown, items: unknown): unknown {
  bytesReceiver(receiver, constructor);
  const result = madeBytes(receiver, "%TypedArray%.of", items.length);
  return written(result, items, items.length, undefined, undefined);
}

/**
 * The prototype that a class whose `extends` clause gives `parent` inherits, with `constructor`
 * telling whether `parent` is one: ClassDefinitionEvaluation's checks of the parent.
 */
export function heritage(parent: unknown, constructor: unknown): unknown {
  if (parent === null) {
    return null;
  }
  if (!constructor) {
    throw new TypeError("Class extends value " + shown(parent) + " is not a constructor or null");
  }
  const prototype: unknown = parent.prototype;
  if (prototype !== null && !isObject(prototype)) {
    throw new TypeError("Class extends value does not have valid prototype property " + shown(prototype));
  }
  return prototype;
}

/** Object.is. */
export function is(a: unknown, b: unknown): boolean {
  return Object.is(a, b);
}

/** Object.keys. */
export function keys(object: unknown): any {
  return Object.keys(object);
}

/** Object.entries. */
export function entries(object: unknown): any {
  return Object.entries(object);
}

/** Object.values. */
export function values(object: unknown): any {
  return Object.values(object);
}

/** Object.fromEntries: each entry of the iterable `entries` defines an own data property. */
export function fromEntries(entries: unknown): any {
  if (entries === undefined || entries === null) {
    throw new TypeError("undefined is not iterable");
  }
  const result: any = {};
  const state: any = openIterator(entries, false);
  for (let k = 0; stepIterator(state, k) !== Infinity; k++) {
    const entry: any = iteratorValue(state);
    try {
      if (!isObject(entry)) {
        throw new TypeError("Iterator value " + text(entry, []) + " is not an entry object");
      }
      const key = propertyKey(entry[0]);
      Object.defineProperty(result, key, {
        value: entry[1],
        writable: true,
        enumerable: true,
        configurable: true,
      });
    } catch (error) {
      closeIterator(state, true);
      throw error;
    }
  }
  return result;
}

/** Object.groupBy: the values of the iterable `items` by the key `callback` gives each. */
export function groupBy(items: unknown, callback: unknown): any {
  if (items === undefined || items === null) {
    throw new TypeError("Object.groupBy called on null or undefined");
  }
  if (typeof callback !== "function") {
    throw new TypeError(text(callback, []) + " is not a function");
  }
  const groups: any = Object.create(null);
  collect(openIterator(items, false), callback, undefined, groups);
  return groups;
}

/** Number.parseFloat of `value` converted to a string. */
export function parseFloat(value: unknown): number {
  return Number.parseFloat(text(value, []));
}

/** Number.parseInt of `value` converted to a string, in base `radix`. */
export function parseInt(value: unknown, radix: unknown): number {
  const digits = text(value, []);
  return Number.parseInt(digits, toNumber(radix));
}

/** String.fromCodePoint of `points`, each converted with ToNumber and checked. */
export function fromCodePoint(points: unknown): string {
  let result = "";
  for (let i = 0; i < points.length; i++) {
    const point = toNumber(points[i]);
    if (!Number.isInteger(point) || point < 0 || point > 0x10ffff) {
      throw new RangeError("Invalid code point " + point);
    }
    result += String.fromCodePoint(point);
  }
  return result;
}

/**
 * Error.captureStackTrace of `target`: an own `stack` accessor whose first read formats the
 * target as Error.prototype.toString does, the whole stack Perry records, and whose write
 * replaces it.
 */
export function captureStackTrace(target: unknown): unknown {
  if (!isObject(target)) {
    throw new TypeError("invalid_argument");
  }
  let stack: unknown;
  let formatted = false;
  const accessors: any = {
    get(): unknown {
      if (!formatted) {
        stack = errorToString(target);
        formatted = true;
      }
      return stack;
    },
    set(value: unknown): void {
      stack = value;
      formatted = true;
    },
  };
  Object.defineProperty(target, "stack", {
    get: accessors.get,
    set: accessors.set,
    enumerable: false,
    configurable: true,
  });
  return undefined;
}

/** The text a `String.prototype` method called on `receiver` works on. */
function stringThis(receiver: unknown, name: string): string {
  if (receiver === null || receiver === undefined) {
    throw new TypeError("String.prototype." + name + " called on null or undefined");
  }
  return text(receiver, []);
}

/**
 * A pattern that a dynamic string's method takes as text: Perry builds no RegExp at run time,
 * so a RegExp, which a regex literal on a string of known type matches, is not supported here.
 */
function stringPattern(pattern: unknown, name: string): string {
  if (Object.prototype.toString.call(pattern) === "[object RegExp]") {
    throw new TypeError("String.prototype." + name + " with a RegExp on a dynamic string is not supported");
  }
  return text(pattern, []);
}

export function concat(receiver: unknown, values: unknown): string {
  let result = stringThis(receiver, "concat");
  for (let i = 0; i < values.length; i++) {
    result += text(values[i], []);
  }
  return result;
}

export function localeCompare(receiver: unknown, that: unknown): number {
  return stringThis(receiver, "localeCompare").localeCompare(text(that, []));
}

export function normalize(receiver: unknown, form: unknown): string {
  const value = stringThis(receiver, "normalize");
  return value.normalize(form === undefined ? "NFC" : text(form, []));
}

export function split(receiver: unknown, separator: unknown, limit: unknown): unknown {
  const value = stringThis(receiver, "split");
  const count = limit === undefined ? 4294967295 : toNumber(limit) >>> 0;
  const pattern = separator === undefined ? "" : stringPattern(separator, "split");
  if (count === 0) {
    return [];
  }
  if (separator === undefined) {
    return [value];
  }
  const parts = value.split(pattern);
  return parts.length > count ? parts.slice(0, count) : parts;
}

/** String.prototype.replace or replaceAll of a text pattern. */
function replaced(receiver: unknown, search: unknown, replacement: unknown, all: boolean): string {
  const name = all ? "replaceAll" : "replace";
  const value = stringThis(receiver, name);
  const pattern = stringPattern(search, name);
  if (typeof replacement !== "function") {
    const template = text(replacement, []);
    return all ? value.replaceAll(pattern, template) : value.replace(pattern, template);
  }
  const positions: number[] = [];
  let position = value.indexOf(pattern);
  while (position !== -1) {
    positions.push(position);
    const next = position + Math.max(pattern.length, 1);
    if (!all || next > value.length) {
      break;
    }
    position = value.indexOf(pattern, next);
  }
  let result = "";
  let end = 0;
  for (const at of positions) {
    result += value.slice(end, at) + text(replacement(pattern, at, value), []);
    end = at + pattern.length;
  }
  return result + value.slice(end);
}

export function replace(receiver: unknown, search: unknown, replacement: unknown): string {
  return replaced(receiver, search, replacement, false);
}

export function replaceAll(receiver: unknown, search: unknown, replacement: unknown): string {
  return replaced(receiver, search, replacement, true);
}

/** String.prototype.match and search build a RegExp from a text pattern, which Perry does not. */
export function match(receiver: unknown): unknown {
  stringThis(receiver, "match");
  throw new TypeError("String.prototype.match on a dynamic string is not supported");
}

export function search(receiver: unknown): unknown {
  stringThis(receiver, "search");
  throw new TypeError("String.prototype.search on a dynamic string is not supported");
}

export function stringToString(receiver: unknown): string {
  if (typeof receiver !== "string") {
    throw new TypeError("String.prototype.toString requires that 'this' be a String");
  }
  return receiver;
}
