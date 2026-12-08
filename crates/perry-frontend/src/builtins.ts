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
declare function date_time(date: Date): number;
declare function date_part(date: Date, part: number): number;
declare function date_set(date: Date, part: number, count: number, a: number, b: number, c: number, d: number): number;
declare function date_iso(date: Date): string;
declare function date_json(date: Date): string | null;
declare function json_array_construct(items: unknown[]): unknown;
declare function json_iter_begin(iterator: unknown): unknown;
declare function json_iter_advance(iterator: unknown, length: number): number;
declare function json_iter_next(iterator: unknown, done: unknown): unknown;
declare function json_collection_iter_next(iterator: unknown, done: unknown): unknown;
declare function string_char_at(text: string, index: number): string;
declare function string_char_code_at(text: string, index: number): number;
declare function string_code_point_at(text: string, index: number): number | undefined;
declare function string_at(text: string, index: number): string | undefined;
declare function string_pad_start(text: string, length: number, fill: string): string;
declare function string_pad_end(text: string, length: number, fill: string): string;
declare function string_slice(text: string, start: number, end: number): string;
declare function string_substring(text: string, start: number, end: number): string;
declare function string_index_of(text: string, search: string, position: number): number;
declare function string_last_index_of(text: string, search: string, position: number): number;
declare function string_starts_with(text: string, search: string, position: number): boolean;
declare function string_ends_with(text: string, search: string, position: number): boolean;
declare function string_trim(text: string): string;
declare function string_trim_start(text: string): string;
declare function string_trim_end(text: string): string;
declare function string_lower(text: string): string;
declare function string_upper(text: string): string;
declare function string_repeat(text: string, count: number): string;
declare function string_normalize(text: string, form: string): string;
declare function string_split(text: string, separator: string): string[];
declare function string_replace(text: string, search: string, replacement: string): string;
declare function string_replace_all(text: string, search: string, replacement: string): string;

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

/** The date a `Date.prototype` method is called on. */
function dateThis<T>(receiver: T): Date {
  return receiver instanceof Date ? receiver : json_date(receiver);
}

export function dateToJSON(this: unknown): string | null { return date_json(dateThis(this)); }
export function dateGetTime(this: unknown): number { return date_time(dateThis(this)); }
export function dateToISOString(this: unknown): string { return date_iso(dateThis(this)); }
export function dateGetFullYear(this: unknown): number { return date_part(dateThis(this), 0); }
export function dateGetMonth(this: unknown): number { return date_part(dateThis(this), 1); }
export function dateGetDate(this: unknown): number { return date_part(dateThis(this), 2); }
export function dateGetDay(this: unknown): number { return date_part(dateThis(this), 3); }
export function dateGetHours(this: unknown): number { return date_part(dateThis(this), 4); }
export function dateGetMinutes(this: unknown): number { return date_part(dateThis(this), 5); }
export function dateGetSeconds(this: unknown): number { return date_part(dateThis(this), 6); }
export function dateGetMilliseconds(this: unknown): number { return date_part(dateThis(this), 7); }
export function dateGetTimezoneOffset(this: unknown): number { return date_part(dateThis(this), 8); }

/** ToNumber of `value`, a setter's argument at `index` of `count`; NaN past them. */
function dateField<T>(value: T, index: number, count: number): number {
  return index < count ? toNumber(value) : NaN;
}

/**
 * Set the fields of the date `receiver` from `part` (year, month, date, hours, minutes,
 * seconds, milliseconds, time) on to the first `count` of `a`, `b`, `c` and `d`.
 */
function dateSet<R, A, B, C, D>(receiver: R, part: number, count: number, a: A, b: B, c: C, d: D): number {
  const date = dateThis(receiver);
  const first = dateField(a, 0, count);
  const second = dateField(b, 1, count);
  const third = dateField(c, 2, count);
  return date_set(date, part, count, first, second, third, dateField(d, 3, count));
}

export function dateSetFullYear<A, B, C>(this: unknown, year: A, month: B, date: C): number {
  return dateSet(this, 0, Math.min(arguments.length, 3), year, month, date, undefined);
}
export function dateSetMonth<A, B>(this: unknown, month: A, date: B): number {
  return dateSet(this, 1, Math.min(arguments.length, 2), month, date, undefined, undefined);
}
export function dateSetDate<A>(this: unknown, date: A): number {
  return dateSet(this, 2, Math.min(arguments.length, 1), date, undefined, undefined, undefined);
}
export function dateSetHours<A, B, C, D>(this: unknown, hour: A, minute: B, second: C, ms: D): number {
  return dateSet(this, 3, Math.min(arguments.length, 4), hour, minute, second, ms);
}
export function dateSetMinutes<A, B, C>(this: unknown, minute: A, second: B, ms: C): number {
  return dateSet(this, 4, Math.min(arguments.length, 3), minute, second, ms, undefined);
}
export function dateSetSeconds<A, B>(this: unknown, second: A, ms: B): number {
  return dateSet(this, 5, Math.min(arguments.length, 2), second, ms, undefined, undefined);
}
export function dateSetMilliseconds<A>(this: unknown, ms: A): number {
  return dateSet(this, 6, Math.min(arguments.length, 1), ms, undefined, undefined, undefined);
}
export function dateSetTime<A>(this: unknown, time: A): number {
  return dateSet(this, 7, Math.min(arguments.length, 1), time, undefined, undefined, undefined);
}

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
 * A pattern that a string method takes as text, which throws `rejection` for a RegExp: the
 * search methods reject one, and Perry builds no RegExp at run time for the others.
 */
function stringPattern<T>(pattern: T, rejection: string): string {
  if (typeof pattern === "string") {
    return pattern;
  }
  if (Object.prototype.toString.call(pattern) === "[object RegExp]") {
    throw new TypeError(rejection);
  }
  return text(pattern, []);
}

/** A position or count argument converted with ToNumber, `absent` when undefined. */
function numberOr<T>(value: T, absent: number): number {
  return value === undefined ? absent : toNumber(value);
}

/** A text argument converted with ToString, `absent` when undefined. */
function textOr<T>(value: T, absent: string): string {
  return value === undefined ? absent : text(value, []);
}

export function charAt<P>(this: unknown, position: P): string { return string_char_at(stringThis(this, "charAt"), numberOr(position, 0)); }
export function charCodeAt<P>(this: unknown, position: P): number { return string_char_code_at(stringThis(this, "charCodeAt"), numberOr(position, 0)); }
export function codePointAt<P>(this: unknown, position: P): number | undefined { return string_code_point_at(stringThis(this, "codePointAt"), numberOr(position, 0)); }
export function at<P>(this: unknown, index: P): string | undefined { return string_at(stringThis(this, "at"), numberOr(index, 0)); }
export function padStart<L, F>(this: unknown, length: L, fill: F): string { return string_pad_start(stringThis(this, "padStart"), numberOr(length, 0), textOr(fill, " ")); }
export function padEnd<L, F>(this: unknown, length: L, fill: F): string { return string_pad_end(stringThis(this, "padEnd"), numberOr(length, 0), textOr(fill, " ")); }
export function stringSlice<S, E>(this: unknown, start: S, end: E): string { return string_slice(stringThis(this, "slice"), numberOr(start, 0), numberOr(end, Infinity)); }
export function substring<S, E>(this: unknown, start: S, end: E): string { return string_substring(stringThis(this, "substring"), numberOr(start, 0), numberOr(end, Infinity)); }
export function indexOf<S, P>(this: unknown, search: S, position: P): number { return string_index_of(stringThis(this, "indexOf"), textOr(search, "undefined"), numberOr(position, 0)); }
export function lastIndexOf<S, P>(this: unknown, search: S, position: P): number { return string_last_index_of(stringThis(this, "lastIndexOf"), textOr(search, "undefined"), numberOr(position, Infinity)); }
export function includes<S, P>(this: unknown, search: S, position: P): boolean { return string_index_of(stringThis(this, "includes"), stringPattern(search, "First argument to String.prototype.includes must not be a regular expression"), numberOr(position, 0)) !== -1; }
export function startsWith<S, P>(this: unknown, search: S, position: P): boolean { return string_starts_with(stringThis(this, "startsWith"), stringPattern(search, "First argument to String.prototype.startsWith must not be a regular expression"), numberOr(position, 0)); }
export function endsWith<S, P>(this: unknown, search: S, position: P): boolean { return string_ends_with(stringThis(this, "endsWith"), stringPattern(search, "First argument to String.prototype.endsWith must not be a regular expression"), numberOr(position, Infinity)); }
export function trim(this: unknown): string { return string_trim(stringThis(this, "trim")); }
export function trimStart(this: unknown): string { return string_trim_start(stringThis(this, "trimStart")); }
export function trimEnd(this: unknown): string { return string_trim_end(stringThis(this, "trimEnd")); }
export function toLowerCase(this: unknown): string { return string_lower(stringThis(this, "toLowerCase")); }
export function toUpperCase(this: unknown): string { return string_upper(stringThis(this, "toUpperCase")); }
export function repeat<C>(this: unknown, count: C): string { return string_repeat(stringThis(this, "repeat"), numberOr(count, 0)); }
export function normalize<F>(this: unknown, form: F): string { return string_normalize(stringThis(this, "normalize"), textOr(form, "NFC")); }

export function localeCompare<T>(this: unknown, that: T): number {
  const value = stringThis(this, "localeCompare");
  const other = textOr(that, "undefined");
  return value < other ? -1 : value > other ? 1 : 0;
}

export function concat<T = string>(this: unknown, ...values: T[]): string {
  let result = stringThis(this, "concat");
  for (let i = 0; i < values.length; i++) {
    result += textOr(values[i], "undefined");
  }
  return result;
}

export function split<S, L>(this: unknown, separator: S, limit: L): string[] {
  const value = stringThis(this, "split");
  const count = numberOr(limit, 4294967295) >>> 0;
  if (count === 0) {
    return [];
  }
  if (separator === undefined) {
    return [value];
  }
  const parts = string_split(value, stringPattern(separator, "String.prototype.split with a RegExp on a dynamic string is not supported"));
  return parts.length > count ? parts.slice(0, count) : parts;
}

/** String.prototype.replace or replaceAll of a text pattern. */
function replaced<T, S, R>(receiver: T, search: S, replacement: R, all: boolean): string {
  const name = all ? "replaceAll" : "replace";
  const value = stringThis(receiver, name);
  const pattern = stringPattern(search, "String.prototype." + name + " with a RegExp on a dynamic string is not supported");
  if (typeof replacement !== "function") {
    const template = textOr(replacement, "undefined");
    return all ? string_replace_all(value, pattern, template) : string_replace(value, pattern, template);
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

export function replace<S, R>(this: unknown, search: S, replacement: R): string { return replaced(this, search, replacement, false); }
export function replaceAll<S, R>(this: unknown, search: S, replacement: R): string { return replaced(this, search, replacement, true); }

export function stringToString(this: unknown): string {
  if (typeof this !== "string") {
    throw new TypeError("String.prototype.toString requires that 'this' be a String");
  }
  return this;
}
