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

/** Whether `value` is an object, as ECMAScript's Type(value) is Object. */
function isObject(value: unknown): boolean {
  return (typeof value === "object" && value !== null) || typeof value === "function";
}

/** Whether `object` has an own enumerable property `key`, as [[GetOwnProperty]] reports it now. */
function enumerable(object: unknown, key: unknown): boolean {
  const own: any = Object.getOwnPropertyDescriptor(object, key);
  return own !== undefined && own.enumerable === true;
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
  if (source === undefined || source === null) {
    throw new TypeError("value is not iterable");
  }
  const method: any = source[Symbol.iterator];
  if (method !== undefined && method !== null) {
    return openWithMethod(source, method);
  }
  if (arrayLike) {
    const state: unknown = Object.create(null);
    state.i = source;
    state.l = lengthOf(source);
    return state;
  }
  throw new TypeError("value is not iterable");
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

/** Extract a genuine `Uint8Array` by internal brand (independent of prototype), or `undefined`. */
function asUint8Array(value: unknown): Uint8Array | undefined {
  if (!ArrayBuffer.isView(value)) {
    return undefined;
  }
  try {
    const bytes: Uint8Array = value as any;
    if (bytes.byteLength >= 0) {
      return bytes;
    }
  } catch {}
  return undefined;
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
 * or a length. Another object's values come from its iterator when it has one, else from its
 * elements up to its length, read through getters; each converts with ToNumber.
 */
export function bytes(source: unknown, offset: unknown, length: unknown): Uint8Array {
  if (!isObject(source) || asUint8Array(source) !== undefined || source instanceof ArrayBuffer) {
    return new Uint8Array(source, offset, length);
  }
  const method: any = source[Symbol.iterator];
  if (method !== undefined && method !== null) {
    // The values of an iterable are all read before the first is converted.
    const state: any = openWithMethod(source, method);
    const values: any[] = [];
    while (stepIterator(state, 0) !== Infinity) {
      values.push(state.v.value);
    }
    const result = new Uint8Array(values.length);
    for (let i = 0; i < values.length; i++) {
      result[i] = toNumber(values[i]);
    }
    return result;
  }
  // An array-like object (including an array whose Symbol.iterator is null or undefined):
  // each element is read and stored in turn.
  const result = new Uint8Array(lengthOf(source));
  for (let i = 0; i < result.length; i++) {
    result[i] = toNumber(source[i]);
  }
  return result;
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
function propertyKey(key: unknown): any {
  const value: any = primitive(key, "string", []);
  return typeof value === "symbol" ? value : "" + value;
}

/**
 * The fields of `attributes` that ToPropertyDescriptor reads, in its order, as a plain object.
 * A getter or setter that is not a function ends the reading, as Node's check does there; the
 * native definition then raises the same error.
 */
function descriptor(attributes: unknown): any {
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
