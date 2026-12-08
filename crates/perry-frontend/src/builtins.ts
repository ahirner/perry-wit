// The built-in functions that a dynamic value can reach, which rows of `engine/boundary/table.rs`
// name; the compiler appends this file to `runtime.ts`. A row's function runs as source code
// does, so its conversions call guest methods, while the `runtime.ts` functions it calls run as
// that module's do. Each ambient `json_` function is the perry-std intrinsic of that name.

declare function json_number_call(value: unknown): number;
declare function json_new_error(message: unknown, options: unknown, name: string): unknown;
declare function json_error_to_string(error: unknown): string;
declare function json_to_object(value: unknown): unknown;
declare function json_bytes_new(source: unknown, offset: unknown, length: unknown): unknown;
declare function json_is_finite(value: unknown): boolean;
declare function json_is_integer(value: unknown): boolean;
declare function json_is_nan(value: unknown): boolean;
declare function json_is_safe_integer(value: unknown): boolean;
declare function json_is_error(value: unknown): boolean;
declare function json_is_array(value: unknown): boolean;
declare function json_is_constructor(value: unknown): boolean;
declare function json_bytes_subarray(bytes: unknown, args: unknown[]): unknown;
declare function json_bytes_set(bytes: unknown, args: unknown[]): unknown;
declare function json_bytes_to_string_tag(value: unknown): unknown;
declare function json_array_join(array: unknown, separator: unknown): string;
declare function json_array_push(array: unknown, items: unknown[]): number;
declare function json_descriptor(object: unknown, key: unknown): unknown;
declare function json_descriptors(object: unknown): unknown;
declare function json_names(object: unknown): unknown;
declare function json_symbols(object: unknown): unknown;
declare function json_has_property(object: unknown, key: unknown, inherited: boolean): boolean;
declare function json_enumerable_property(object: unknown, key: unknown): boolean;
declare function json_create_with(prototype: unknown, properties: unknown): unknown;
declare function json_define_property(object: unknown, key: unknown, descriptor: unknown): unknown;
declare function json_define_properties(object: unknown, properties: unknown): unknown;
declare function json_get_prototype(object: unknown): unknown;
declare function json_set_prototype(object: unknown, prototype: unknown): unknown;
declare function json_is_extensible(object: unknown): boolean;
declare function json_is_frozen(object: unknown): boolean;
declare function json_is_sealed(object: unknown): boolean;
declare function json_object_to_string(value: unknown): string;
declare function json_date(value: unknown): Date;
declare function json_array_construct(items: unknown[]): unknown;
declare function json_iter_begin(iterator: unknown): unknown;
declare function json_iter_advance(iterator: unknown, length: number): number;
declare function json_iter_next(iterator: unknown, done: unknown): unknown;
declare function json_collection_iter_next(iterator: unknown, done: unknown): unknown;
declare function string_pad_start(text: string, length: number, fill: string): string;

export function numberCall(...values: unknown[]): number { return values.length === 0 ? 0 : json_number_call(values[0]); }
export function stringCall(...values: unknown[]): string { return values.length === 0 ? "" : String(values[0]); }
export function errorCall(message: unknown, options: unknown): unknown { return json_new_error(message, options, "Error"); }
export function typeErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message, options, "TypeError"); }
export function rangeErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message, options, "RangeError"); }
export function referenceErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message, options, "ReferenceError"); }
export function syntaxErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message, options, "SyntaxError"); }
export function objectCall(value: unknown): unknown { return json_to_object(value); }
/** `Array` called with `items`; a subclass instance holds its prototype, so the array is a dynamic one. */
export function arrayCall(...items: unknown[]): unknown { return json_array_construct(items); }
export function uint8ArrayCall(source: unknown, offset: unknown, length: unknown): unknown { return json_bytes_new(source, offset, length); }

export function numberIsFinite(value: unknown): boolean { return json_is_finite(value); }
export function numberIsInteger(value: unknown): boolean { return json_is_integer(value); }
export function numberIsNaN(value: unknown): boolean { return json_is_nan(value); }
export function numberIsSafeInteger(value: unknown): boolean { return json_is_safe_integer(value); }
export function parseFloat(value: unknown): number { return Number.parseFloat(text(value, [])); }
export function parseInt(value: unknown, radix: unknown): number { return Number.parseInt(text(value, []), toNumber(radix)); }
export function errorIsError(value: unknown): boolean { return json_is_error(value); }
export function arrayIsArray(value: unknown): boolean { return json_is_array(value); }
export function arrayFromCall(this: unknown, items: unknown, map: unknown, self: unknown): unknown { return arrayFrom(this, json_is_constructor(this), items, map, self); }
export function arrayOfCall(this: unknown, ...items: unknown[]): unknown { return arrayOf(this, json_is_constructor(this), items); }
export function typedArrayFromCall(this: unknown, source: unknown, map: unknown, self: unknown): unknown { return typedArrayFrom(this, json_is_constructor(this), source, map, self); }
export function typedArrayOfCall(this: unknown, ...items: unknown[]): unknown { return typedArrayOf(this, json_is_constructor(this), items); }
export function objectAssign(target: unknown, ...sources: unknown[]): unknown { return assign(target, sources); }
export function objectGetOwnPropertyDescriptor(object: unknown, key: unknown): unknown { return json_descriptor(object, key); }
export function objectGetOwnPropertyDescriptors(object: unknown): unknown { return json_descriptors(object); }
export function objectGetOwnPropertyNames(object: unknown): unknown { return json_names(object); }
export function objectGetOwnPropertySymbols(object: unknown): unknown { return json_symbols(object); }
export function objectHasOwn(object: unknown, key: unknown): boolean { return json_has_property(object, key, false); }
export function is(a: unknown, b: unknown): boolean { return Object.is(a, b); }
export function objectCreate(prototype: unknown, properties: unknown): unknown { return json_create_with(prototype, properties); }
export function objectDefineProperties(object: unknown, properties: unknown): unknown { return json_define_properties(object, properties); }
export function objectDefineProperty(object: unknown, key: unknown, descriptor: unknown): unknown { return json_define_property(object, key, descriptor); }
export function objectGetPrototypeOf(object: unknown): unknown { return json_get_prototype(object); }
export function objectSetPrototypeOf(object: unknown, prototype: unknown): unknown { return json_set_prototype(object, prototype); }
export function objectIsExtensible(object: unknown): boolean { return json_is_extensible(object); }
export function objectIsFrozen(object: unknown): boolean { return json_is_frozen(object); }
export function objectIsSealed(object: unknown): boolean { return json_is_sealed(object); }
export function keys(object: unknown): any { return Object.keys(object); }
export function entries(object: unknown): any { return Object.entries(object); }
export function values(object: unknown): any { return Object.values(object); }

/** String.fromCodePoint of `points`, each converted with ToNumber and checked. */
export function fromCodePoint(...points: unknown[]): string {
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

/** `get [Symbol.species]` and an iterator's `[Symbol.iterator]`. */
export function receiverOf(this: unknown): unknown { return this; }
export function objectToString(this: unknown): string { const tag = toStringTag(this); return tag === undefined ? json_object_to_string(this) : tag; }
export function objectHasOwnProperty(this: unknown, key: unknown): boolean { return json_has_property(this, key, false); }
export function objectPropertyIsEnumerable(this: unknown, key: unknown): boolean { return json_enumerable_property(this, key); }
export function errorPrototypeToString(this: unknown): string { return json_error_to_string(this); }
export function arrayPush(this: unknown, ...items: unknown[]): number { return json_array_push(this, items); }
export function arrayJoin(this: unknown, separator: unknown): string { return json_array_join(this, separator); }
export function arrayToString(this: unknown): string { return json_array_join(this, undefined); }
export function arrayIteratorNext(this: unknown): unknown { const source = json_iter_begin(this); return arrayIterValue(source, json_iter_advance(this, arrayIterLength(source))); }
export function stringIteratorNext(this: unknown): unknown { return json_iter_next(this, "done"); }
export function collectionIteratorNext(this: unknown): unknown { return json_collection_iter_next(this, "done"); }

/** The byte view a `%TypedArray%.prototype` method is called on, which Node's error names as `name`. */
function bytesThis(receiver: unknown, name?: string): Uint8Array {
  const bytes = asUint8Array(receiver);
  if (bytes === undefined) {
    const incompatible = "Method " + name + " called on incompatible receiver " + shown(receiver);
    throw new TypeError(name === undefined ? "this is not a typed array." : incompatible);
  }
  return bytes;
}

export function bytesBuffer(this: unknown): ArrayBuffer { return bytesThis(this, "get %TypedArray%.prototype.buffer").buffer; }
export function bytesByteOffset(this: unknown): number { return bytesThis(this, "get TypedArray.prototype.byteOffset").byteOffset; }
export function bytesByteLength(this: unknown): number { return bytesThis(this, "get TypedArray.prototype.byteLength").length; }
export function bytesLength(this: unknown): number { return bytesThis(this, "get TypedArray.prototype.length").length; }
export function bytesSlice(this: unknown, start: unknown, end: unknown): unknown { return bytesThis(this, "%TypedArray%.prototype.slice").slice(start, end); }
export function bytesFill(this: unknown, value: unknown, start: unknown, end: unknown): unknown { bytesThis(this).fill(value, start, end); return this; }
export function bytesSubarray(this: unknown, ...args: unknown[]): unknown { bytesThis(this, "%TypedArray%.prototype.subarray"); return json_bytes_subarray(this, args); }
export function bytesSet(this: unknown, ...args: unknown[]): unknown { return json_bytes_set(this, args); }
export function bytesJoin(this: unknown, separator: unknown): string { return json_array_join(bytesThis(this, "%TypedArray%.prototype.join"), separator); }
export function bytesToStringTag(this: unknown): unknown { return json_bytes_to_string_tag(this); }

/** The buffer `ArrayBuffer.prototype.byteLength` reads. */
function bufferThis(receiver: unknown): ArrayBuffer {
  if (!(receiver instanceof ArrayBuffer)) {
    throw new TypeError("Method get ArrayBuffer.prototype.byteLength called on incompatible receiver " + shown(receiver));
  }
  return receiver;
}

export function bufferByteLength(this: unknown): number { return bufferThis(this).byteLength; }

export function dateToJSON(this: unknown): unknown { return json_date(this).toJSON(); }
export function dateGetTime(this: unknown): number { return json_date(this).getTime(); }
export function dateToISOString(this: unknown): string { return json_date(this).toISOString(); }
export function dateGetFullYear(this: unknown): number { return json_date(this).getUTCFullYear(); }
export function dateGetMonth(this: unknown): number { return json_date(this).getUTCMonth(); }
export function dateGetDate(this: unknown): number { return json_date(this).getUTCDate(); }
export function dateGetDay(this: unknown): number { return json_date(this).getUTCDay(); }
export function dateGetHours(this: unknown): number { return json_date(this).getUTCHours(); }
export function dateGetMinutes(this: unknown): number { return json_date(this).getUTCMinutes(); }
export function dateGetSeconds(this: unknown): number { return json_date(this).getUTCSeconds(); }
export function dateGetMilliseconds(this: unknown): number { return json_date(this).getUTCMilliseconds(); }
export function dateGetTimezoneOffset(this: unknown): number { return json_date(this).getTimezoneOffset(); }

/** The text a `String.prototype` method called on `receiver` works on. */
function stringThis<T>(receiver: T, name: string): string {
  if (typeof receiver === "string") {
    return receiver;
  }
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

export function charAt(this: unknown, position: unknown): string { return stringThis(this, "charAt").charAt(position); }
export function charCodeAt(this: unknown, position: unknown): number { return stringThis(this, "charCodeAt").charCodeAt(position); }
export function codePointAt(this: unknown, position: unknown): unknown { return stringThis(this, "codePointAt").codePointAt(position); }
export function at(this: unknown, index: unknown): unknown { return stringThis(this, "at").at(index); }
/** A numeric argument converted with ToNumber, `absent` when undefined. */
function numberOr<T>(value: T, absent: number): number {
  return typeof value === "number" ? value : value === undefined ? absent : toNumber(value);
}

/** A text argument converted with ToString, `absent` when undefined. */
function textOr<T>(value: T, absent: string): string {
  return typeof value === "string" ? value : value === undefined ? absent : text(value, []);
}

export function padStart<L, F>(this: unknown, length?: L, fill?: F): string {
  return string_pad_start(stringThis(this, "padStart"), numberOr(length, 0), textOr(fill, " "));
}
export function padEnd(this: unknown, length: unknown, fill: unknown): string { return stringThis(this, "padEnd").padEnd(length, fill); }
export function stringSlice(this: unknown, start: unknown, end: unknown): string { return stringThis(this, "slice").slice(start, end); }
export function substring(this: unknown, start: unknown, end: unknown): string { return stringThis(this, "substring").substring(start, end); }
export function indexOf(this: unknown, search: unknown, position: unknown): number { return stringThis(this, "indexOf").indexOf(search, position); }
export function lastIndexOf(this: unknown, search: unknown, position: unknown): number { return stringThis(this, "lastIndexOf").lastIndexOf(search, position); }
export function includes(this: unknown, search: unknown, position: unknown): boolean { return stringThis(this, "includes").includes(search, position); }
export function startsWith(this: unknown, search: unknown, position: unknown): boolean { return stringThis(this, "startsWith").startsWith(search, position); }
export function endsWith(this: unknown, search: unknown, position: unknown): boolean { return stringThis(this, "endsWith").endsWith(search, position); }
export function trim(this: unknown): string { return stringThis(this, "trim").trim(); }
export function trimStart(this: unknown): string { return stringThis(this, "trimStart").trimStart(); }
export function trimEnd(this: unknown): string { return stringThis(this, "trimEnd").trimEnd(); }
export function toLowerCase(this: unknown): string { return stringThis(this, "toLowerCase").toLowerCase(); }
export function toUpperCase(this: unknown): string { return stringThis(this, "toUpperCase").toUpperCase(); }
export function repeat(this: unknown, count: unknown): string { return stringThis(this, "repeat").repeat(count); }
export function localeCompare(this: unknown, that: unknown): number { return stringThis(this, "localeCompare").localeCompare(text(that, [])); }
export function normalize(this: unknown, form: unknown): string { return stringThis(this, "normalize").normalize(form === undefined ? "NFC" : text(form, [])); }

export function concat(this: unknown, ...values: unknown[]): string {
  let result = stringThis(this, "concat");
  for (let i = 0; i < values.length; i++) {
    result += text(values[i], []);
  }
  return result;
}

export function split(this: unknown, separator: unknown, limit: unknown): unknown {
  const value = stringThis(this, "split");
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

export function replace(this: unknown, search: unknown, replacement: unknown): string { return replaced(this, search, replacement, false); }
export function replaceAll(this: unknown, search: unknown, replacement: unknown): string { return replaced(this, search, replacement, true); }

export function stringToString(this: unknown): string {
  if (typeof this !== "string") {
    throw new TypeError("String.prototype.toString requires that 'this' be a String");
  }
  return this;
}
