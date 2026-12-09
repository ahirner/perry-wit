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
declare function bytes_length(bytes: Uint8Array): number;
declare function bytes_join(bytes: Uint8Array, separator: string): string;
declare function bytes_offset(bytes: Uint8Array): number;
declare function bytes_buffer(bytes: Uint8Array): ArrayBuffer;
declare function bytes_slice(bytes: Uint8Array, start: number, end: number): Uint8Array;
declare function bytes_subarray(bytes: Uint8Array, start: number, end: number): Uint8Array;
declare function bytes_fill(bytes: Uint8Array, value: number, start: number, end: number): void;
declare function bytes_set_from(bytes: Uint8Array, source: Uint8Array, offset: number): void;
declare function bytes_to_base64(bytes: Uint8Array, url: boolean, omitPadding: boolean): string;
declare function bytes_from_base64(text: string, url: boolean, tail: string): Uint8Array;
declare function bytes_set_from_base64(bytes: Uint8Array, text: string, url: boolean, tail: string, counts: number[]): void;
declare function buffer_length(buffer: ArrayBuffer): number;
declare function data_view_buffer(view: DataView): ArrayBuffer;
declare function data_view_offset(view: DataView): number;
declare function data_view_length(view: DataView): number;
declare function data_view_get_i32(view: DataView, offset: number, little: boolean, outside: string): number;
declare function data_view_get_u32(view: DataView, offset: number, little: boolean, outside: string): number;
declare function data_view_set_u32(view: DataView, offset: number, value: number, little: boolean, outside: string): void;
declare function data_view_set_f64(view: DataView, offset: number, value: number, little: boolean, outside: string): void;
declare function json_bytes_to_string_tag(value: unknown): unknown;
declare function json_array_join(array: unknown, separator: unknown): string;
/** Whether the types prove `value` an instance of the built-in class `name`, false for a dynamic value: a constant. */
declare function instanceOf<T>(value: T, name: string): boolean;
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
declare function date_from_time(time: number): Date;
declare function date_now(): number;
declare function date_parse(text: string): number;
declare function date_utc(year: number, month: number, day: number, hours: number, minutes: number, seconds: number, ms: number): number;
declare function date_part(date: Date, part: number): number;
declare function date_set(date: Date, part: number, count: number, a: number, b: number, c: number, d: number): number;
declare function date_iso(date: Date): string;
declare function date_json(date: Date): string | null;
declare function date_text(date: Date, form: number, names: string, zone: string): string;
declare function json_array_construct(items: unknown[]): unknown;
declare function json_iter_begin(iterator: unknown): unknown;
declare function json_iter_advance(iterator: unknown, length: number): number;
declare function json_iter_next(iterator: unknown, done: unknown): unknown;
declare function json_collection_iter_next(iterator: unknown, done: unknown): unknown;
declare function string_from_code_point(point: number): string;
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
declare function number_to_string(value: number): string;
declare function number_to_string_radix(value: number, radix: number): string;
declare function number_to_fixed(value: number, digits: number): string;
declare function bigint_to_string(value: bigint, radix: number): string;
declare function bigint_display(value: bigint): string;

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
export function uint8ArrayNew(source: unknown, offset: unknown, length: unknown): unknown { return json_bytes_new(source, offset, length); }
export function uint8ArrayCall(): never { throw new TypeError("Constructor Uint8Array requires 'new'"); }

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

/**
 * String.fromCodePoint of `points`, each converted with ToNumber and checked. A surrogate code
 * point throws, since Perry strings hold Unicode scalars.
 */
export function fromCodePoint<T>(...points: T[]): string {
  let result = "";
  for (let i = 0; i < points.length; i++) {
    const point = toNumber(points[i]);
    if (!Number.isInteger(point) || point < 0 || point > 0x10ffff) {
      throw new RangeError("Invalid code point " + point);
    }
    result += string_from_code_point(point);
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
export function arrayToString(this: unknown): string { return instanceOf(this, "Uint8Array") ? bytes_join(this, ",") : json_array_join(this, undefined); }
/** The receiver of the `Array.prototype` method `name`, which ToObject rejects when absent. */
function objectThis<T>(receiver: T, name: string) {
  if (receiver === undefined || receiver === null) {
    throw new TypeError("Array.prototype." + name + " called on null or undefined");
  }
  return typeof receiver === "object" || typeof receiver === "function" ? receiver : json_to_object(receiver);
}
/** ToIntegerOrInfinity of `value`. */
function integerOf<T>(value: T): number {
  const number = Math.trunc(toNumber(value));
  return number === number ? number + 0 : 0;
}
/** Where a search from the relative index `from` starts in a list of `length` values. */
function searchStart<F>(from: F, length: number): number {
  const index = integerOf(from);
  return index < 0 ? Math.max(length + index, 0) : index;
}
export function arrayAt<I>(this: unknown, index: I) {
  const array = objectThis(this, "at");
  const length = lengthOf(array);
  const relative = integerOf(index);
  const position = relative < 0 ? length + relative : relative;
  return position < 0 || position >= length ? undefined : array[position];
}
export function arrayReverse(this: unknown) {
  const array = objectThis(this, "reverse");
  const length = lengthOf(array);
  for (let lower = 0; lower < Math.floor(length / 2); lower++) {
    const upper = length - lower - 1;
    const present = lower in array;
    const left = present ? array[lower] : undefined;
    if (upper in array) {
      array[lower] = array[upper];
      if (present) { array[upper] = left; } else { delete array[upper]; }
    } else if (present) {
      delete array[lower];
      array[upper] = left;
    }
  }
  return array;
}
export function arrayToReversed(this: unknown) {
  const array = objectThis(this, "toReversed");
  const result = [];
  for (let i = lengthOf(array) - 1; i >= 0; i--) { result.push(array[i]); }
  return result;
}
export function arrayIndexOf<V, F>(this: unknown, search: V, from: F): number {
  const array = objectThis(this, "indexOf");
  const length = lengthOf(array);
  for (let i = length === 0 ? 0 : searchStart(from, length); i < length; i++) {
    if (i in array && array[i] === search) { return i; }
  }
  return -1;
}
export function arrayLastIndexOf<V, F>(this: unknown, search: V, from: F): number {
  const array = objectThis(this, "lastIndexOf");
  const length = lengthOf(array);
  if (length === 0) { return -1; }
  const index = arguments.length > 1 ? integerOf(from) : length - 1;
  for (let i = index < 0 ? length + index : Math.min(index, length - 1); i >= 0; i--) {
    if (i in array && array[i] === search) { return i; }
  }
  return -1;
}
export function arrayIncludes<V, F>(this: unknown, search: V, from: F): boolean {
  const array = objectThis(this, "includes");
  const length = lengthOf(array);
  for (let i = length === 0 ? 0 : searchStart(from, length); i < length; i++) {
    const value = array[i];
    if (value === search || (value !== value && search !== search)) { return true; }
  }
  return false;
}
/** The `callback` of an `Array.prototype` method, which must be a function. */
function callable<F>(callback: F): F {
  if (typeof callback !== "function") { throw notFunction(callback); }
  return callback;
}
function sortedElements<A, F>(array: A, compare: F, length: number, readHoles: boolean) {
  const values = [];
  for (let i = 0; i < length; i++) {
    if (readHoles || i in array) { values.push(array[i]); }
  }
  for (let i = 1; i < values.length; i++) {
    const value = values[i];
    let j = i;
    while (j > 0) {
      const previous = values[j - 1];
      if (value === undefined || (previous !== undefined && !(typeof compare === "function"
        ? toNumber(compare(previous, value)) > 0
        : text(previous, []) > text(value, [])))) { break; }
      values[j] = previous;
      j--;
    }
    values[j] = value;
  }
  return values;
}
function sortReceiver<A, F>(receiver: A, compare: F, name: string) {
  if (typeof compare !== "function" && compare !== undefined) {
    throw new TypeError("The comparison function must be either a function or undefined: " + shown(compare));
  }
  return objectThis(receiver, name);
}
export function arraySort<F>(this: unknown, compare: F) {
  const array = sortReceiver(this, compare, "sort");
  const length = lengthOf(array);
  const values = sortedElements(array, compare, length, false);
  let i = 0;
  for (; i < values.length; i++) { array[i] = values[i]; }
  for (; i < length; i++) { delete array[i]; }
  return array;
}
export function arrayToSorted<F>(this: unknown, compare: F) {
  const array = sortReceiver(this, compare, "toSorted");
  return sortedElements(array, compare, lengthOf(array), true);
}
export function arrayFind<F, S>(this: unknown, predicate: F, self: S) {
  const array = objectThis(this, "find");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    const value = array[i];
    if (test.call(self, value, i, array)) { return value; }
  }
  return undefined;
}
export function arrayFindLast<F, S>(this: unknown, predicate: F, self: S) {
  const array = objectThis(this, "findLast");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = length - 1; i >= 0; i--) {
    const value = array[i];
    if (test.call(self, value, i, array)) { return value; }
  }
  return undefined;
}
export function arrayFindIndex<F, S>(this: unknown, predicate: F, self: S): number {
  const array = objectThis(this, "findIndex");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    if (test.call(self, array[i], i, array)) { return i; }
  }
  return -1;
}
export function arrayFindLastIndex<F, S>(this: unknown, predicate: F, self: S): number {
  const array = objectThis(this, "findLastIndex");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = length - 1; i >= 0; i--) {
    if (test.call(self, array[i], i, array)) { return i; }
  }
  return -1;
}
export function arrayForEach<F, S>(this: unknown, callback: F, self: S): void {
  const array = objectThis(this, "forEach");
  const length = lengthOf(array);
  const visit = callable(callback);
  for (let i = 0; i < length; i++) {
    if (i in array) { visit.call(self, array[i], i, array); }
  }
}
export function arraySome<F, S>(this: unknown, predicate: F, self: S): boolean {
  const array = objectThis(this, "some");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    if (i in array && test.call(self, array[i], i, array)) { return true; }
  }
  return false;
}
export function arrayEvery<F, S>(this: unknown, predicate: F, self: S): boolean {
  return everyElement(objectThis(this, "every"), predicate, self);
}
export function bytesEvery<F, S>(this: unknown, predicate: F, self: S): boolean {
  return everyElement(bytesThis(this), predicate, self);
}
function everyElement<A, F, S>(array: A, predicate: F, self: S): boolean {
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    if (i in array && !test.call(self, array[i], i, array)) { return false; }
  }
  return true;
}
export function arrayIteratorNext(this: unknown): unknown { const source = json_iter_begin(this); return arrayIterValue(source, json_iter_advance(this, arrayIterLength(source))); }
export function stringIteratorNext(this: unknown): unknown { return json_iter_next(this, "done"); }
export function collectionIteratorNext(this: unknown): unknown { return json_collection_iter_next(this, "done"); }

/** The byte view a `%TypedArray%.prototype` method is called on, which Node's error names as `name`. */
function bytesThis<T>(receiver: T, name?: string): Uint8Array {
  if (isUint8Array(receiver)) {
    return receiver;
  }
  const incompatible = "Method " + name + " called on incompatible receiver " + shown(receiver);
  throw new TypeError(name === undefined ? "this is not a typed array." : incompatible);
}

export function bytesBuffer(this: unknown): ArrayBuffer { return bytes_buffer(bytesThis(this, "get %TypedArray%.prototype.buffer")); }
export function bytesByteOffset(this: unknown): number { return bytes_offset(bytesThis(this, "get TypedArray.prototype.byteOffset")); }
export function bytesByteLength(this: unknown): number { return bytes_length(bytesThis(this, "get TypedArray.prototype.byteLength")); }
export function bytesLength(this: unknown): number { return bytes_length(bytesThis(this, "get TypedArray.prototype.length")); }
export function bytesSlice<S, E>(this: unknown, start: S, end: E): Uint8Array {
  const bytes = bytesThis(this, "%TypedArray%.prototype.slice");
  return bytes_slice(bytes, numberOr(start, 0), numberOr(end, Infinity));
}
export function bytesFill<V, S, E>(this: unknown, value: V, start: S, end: E): Uint8Array {
  const bytes = bytesThis(this);
  bytes_fill(bytes, toNumber(value), numberOr(start, 0), numberOr(end, Infinity));
  return bytes;
}
export function bytesSubarray<S, E>(this: unknown, start: S, end: E): Uint8Array {
  const bytes = bytesThis(this, "%TypedArray%.prototype.subarray");
  return bytes_subarray(bytes, numberOr(start, 0), numberOr(end, Infinity));
}
export function bytesSet<S, O>(this: unknown, source: S, offset: O): void {
  const bytes = bytesThis(this);
  const at = numberOr(offset, 0);
  if (isUint8Array(source)) {
    bytes_set_from(bytes, source, at);
  } else {
    bytes_set_from(bytes, arrayLikeBytes(source), at);
  }
}

/** The elements of the array-like `source`, converted as byte view elements. */
function arrayLikeBytes<T>(source: T): Uint8Array {
  if (source === null || source === undefined) {
    throw new TypeError("Cannot convert undefined or null to object");
  }
  const length = lengthOf(source);
  const bytes = new Uint8Array(length);
  for (let i = 0; i < length; i++) {
    bytes[i] = toNumber(source[i]);
  }
  return bytes;
}
export function bytesJoin<S>(this: unknown, separator: S): string { return bytes_join(bytesThis(this, "%TypedArray%.prototype.join"), textOr(separator, ",")); }
export function bytesToStringTag(this: unknown): unknown { return json_bytes_to_string_tag(this); }

/** The options object of a base64 method, which only `undefined` omits. */
function base64Options<T>(options: T): unknown {
  if (options !== undefined && !isObject(options)) {
    throw new TypeError("invalid_argument");
  }
  return options;
}

/** Whether the `alphabet` of base64 `options` selects base64url. */
function base64Url(options: unknown): boolean {
  const alphabet = options === undefined ? undefined : (options as any).alphabet;
  if (alphabet === undefined || alphabet === "base64") {
    return false;
  }
  if (alphabet !== "base64url") {
    throw new TypeError("invalid option " + String(alphabet));
  }
  return true;
}

/** The `lastChunkHandling` of base64 `options`. */
function base64Tail(options: unknown): string {
  const tail = options === undefined ? undefined : (options as any).lastChunkHandling;
  if (tail === undefined) {
    return "loose";
  }
  if (tail !== "loose" && tail !== "strict" && tail !== "stop-before-partial") {
    throw new TypeError("invalid option " + String(tail));
  }
  return tail;
}

/** The text a base64 decoder reads, which must be a string. */
function base64Input<T>(text: T): string {
  if (typeof text !== "string") {
    throw new TypeError("input argument must be a string");
  }
  return text;
}

export function bytesToBase64<O>(this: unknown, options: O): string {
  const bytes = bytesThis(this, "Uint8Array.prototype.toBase64");
  const settings = base64Options(options);
  const url = base64Url(settings);
  const omitPadding = settings === undefined ? false : !!(settings as any).omitPadding;
  return bytes_to_base64(bytes, url, omitPadding);
}

export function bytesFromBase64<T, O>(text: T, options: O): Uint8Array {
  const input = base64Input(text);
  const settings = base64Options(options);
  const url = base64Url(settings);
  return bytes_from_base64(input, url, base64Tail(settings));
}

export function bytesSetFromBase64<T, O>(this: unknown, text: T, options: O): { read: number; written: number } {
  const bytes = bytesThis(this, "Uint8Array.prototype.setFromBase64");
  const input = base64Input(text);
  const settings = base64Options(options);
  const url = base64Url(settings);
  const counts = [0, 0];
  bytes_set_from_base64(bytes, input, url, base64Tail(settings), counts);
  return { read: counts[0], written: counts[1] };
}

/** The buffer `ArrayBuffer.prototype.byteLength` reads. */
function bufferThis<T>(receiver: T): ArrayBuffer {
  if (!(receiver instanceof ArrayBuffer)) {
    throw new TypeError("Method get ArrayBuffer.prototype.byteLength called on incompatible receiver " + shown(receiver));
  }
  return receiver;
}

export function bufferByteLength(this: unknown): number { return buffer_length(bufferThis(this)); }

/** The view a `DataView.prototype` member `name` is called on. */
function viewThis<T>(receiver: T, name: string): DataView {
  if (!(receiver instanceof DataView)) {
    throw new TypeError("Method " + name + " called on incompatible receiver " + shown(receiver));
  }
  return receiver;
}

export function viewBuffer(this: unknown): ArrayBuffer { return data_view_buffer(viewThis(this, "get DataView.prototype.buffer")); }
export function viewByteLength(this: unknown): number { return data_view_length(viewThis(this, "get DataView.prototype.byteLength")); }
export function viewByteOffset(this: unknown): number { return data_view_offset(viewThis(this, "get DataView.prototype.byteOffset")); }
/**
 * ToNumber of a request index `offset`. ToIndex rejects one that is negative or past 2^53 - 1
 * before `value` converts, which only an object or function can observe; for a primitive the
 * natives check it with the view's bounds.
 */
function viewIndex<O, V>(offset: O, value: V): number {
  const index = numberOr(offset, 0);
  if ((typeof value === "object" || typeof value === "function") && (index <= -1 || index >= 9007199254740992)) {
    throw new RangeError("Offset is outside the bounds of the DataView");
  }
  return index;
}
export function viewGetInt32<O, L>(this: unknown, offset: O, little: L): number {
  return data_view_get_i32(viewThis(this, "DataView.prototype.getInt32"), numberOr(offset, 0), !!little, "Offset is outside the bounds of the DataView");
}
export function viewGetUint32<O, L>(this: unknown, offset: O, little: L): number {
  return data_view_get_u32(viewThis(this, "DataView.prototype.getUint32"), numberOr(offset, 0), !!little, "Offset is outside the bounds of the DataView");
}
export function viewSetUint32<O, V, L>(this: unknown, offset: O, value: V, little: L): void {
  const view = viewThis(this, "DataView.prototype.setUint32");
  data_view_set_u32(view, viewIndex(offset, value), toNumber(value), !!little, "Offset is outside the bounds of the DataView");
}
export function viewSetFloat64<O, V, L>(this: unknown, offset: O, value: V, little: L): void {
  const view = viewThis(this, "DataView.prototype.setFloat64");
  data_view_set_f64(view, viewIndex(offset, value), toNumber(value), !!little, "Offset is outside the bounds of the DataView");
}

/** The date a `Date.prototype` method is called on. */
/** The receiver of the `Number.prototype` method `name`. */
function numberThis<T>(receiver: T, name: string): number {
  if (typeof receiver === "number") { return receiver; }
  throw new TypeError("Number.prototype." + name + " requires that 'this' be a Number");
}

/** The radix of a `toString` call: an integer from 2 to 36. */
function radixOf<R>(radix: R): number {
  const value = Math.trunc(toNumber(radix));
  if (value >= 2 && value <= 36) { return value; }
  throw new RangeError("toString() radix argument must be between 2 and 36");
}

export function numberToString<R>(this: unknown, radix: R): string {
  const value = numberThis(this, "toString");
  return radix === undefined ? number_to_string(value) : number_to_string_radix(value, radixOf(radix));
}

export function numberToFixed<D>(this: unknown, digits: D): string {
  return number_to_fixed(numberThis(this, "toFixed"), toNumber(digits));
}

function bigintThis<T>(receiver: T): bigint {
  if (typeof receiver === "bigint") { return receiver; }
  throw new TypeError("BigInt.prototype.toString requires that 'this' be a BigInt");
}

export function bigintToString<R>(this: unknown, radix: R): string {
  const value = bigintThis(this);
  return radix === undefined ? bigint_display(value) : bigint_to_string(value, radixOf(radix));
}

/** The time value of the UTC fields of which a call passes `count`. */
function utcTime<Y, M, D, H, N, S, L>(count: number, year: Y, month: M, day: D, hours: H, minutes: N, seconds: S, ms: L): number {
  return date_utc(toNumber(year), count > 1 ? toNumber(month) : 0, count > 2 ? toNumber(day) : 1,
    count > 3 ? toNumber(hours) : 0, count > 4 ? toNumber(minutes) : 0, count > 5 ? toNumber(seconds) : 0,
    count > 6 ? toNumber(ms) : 0);
}

export function dateUTC<Y, M, D, H, N, S, L>(year: Y, month: M, day: D, hours: H, minutes: N, seconds: S, ms: L): number {
  return utcTime(arguments.length, year, month, day, hours, minutes, seconds, ms);
}

export function dateNow(): number { return date_now(); }
export function dateParse<T>(text: T): number { return date_parse(String(text)); }
/** `Date()`, which ignores its arguments. */
export function dateCall(): string { return dateText(date_from_time(date_now()), 0); }

/** `new Date(...)`: now, a Date's time, a parsed string, a time value, or fields, local time being UTC. */
export function dateNew<Y, M, D, H, N, S, L>(year: Y, month: M, day: D, hours: H, minutes: N, seconds: S, ms: L): Date {
  const count = arguments.length;
  if (count === 0) { return date_from_time(date_now()); }
  if (count > 1) { return date_from_time(utcTime(count, year, month, day, hours, minutes, seconds, ms)); }
  if (year instanceof Date) { return date_from_time(date_time(year)); }
  if (typeof year === "string") { return date_from_time(date_parse(year)); }
  if (typeof year !== "object" && typeof year !== "function") { return date_from_time(toNumber(year)); }
  const value = primitive(year, "default", []);
  return date_from_time(typeof value === "string" ? date_parse(value) : toNumber(value));
}

function dateThis<T>(receiver: T): Date {
  return receiver instanceof Date ? receiver : json_date(receiver);
}

export function dateToJSON(this: unknown): string | null { return date_json(dateThis(this)); }
export function dateGetTime(this: unknown): number { return date_time(dateThis(this)); }
export function dateToISOString(this: unknown): string { return date_iso(dateNamed(this, "toISOString")); }

/** The date the `Date.prototype` string method `name` is called on. */
function dateNamed<T>(receiver: T, name: string): Date {
  if (receiver instanceof Date) { return receiver; }
  throw new TypeError("Method Date.prototype." + name + " called on incompatible receiver " + shown(receiver));
}

/** `date` as `Date.prototype.toString` (`form` 0) and its relatives show it, in UTC. */
function dateText(date: Date, form: number): string {
  const time = date_time(date);
  const names = "SunMonTueWedThuFriSatJanFebMarAprMayJunJulAugSepOctNovDec";
  return time === time ? date_text(date, form, names, " GMT+0000 (Coordinated Universal Time)") : "Invalid Date";
}

export function dateToString(this: unknown): string { return dateText(dateNamed(this, "toString"), 0); }
export function dateToDateString(this: unknown): string { return dateText(dateNamed(this, "toDateString"), 1); }
export function dateToTimeString(this: unknown): string { return dateText(dateNamed(this, "toTimeString"), 2); }
export function dateToUTCString(this: unknown): string { return dateText(dateNamed(this, "toUTCString"), 3); }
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

// Temporal in the ISO calendar. Parts, units and overflow are the codes of
// `perry_abi::layout::time`: overflow reject 0 and constrain 1, units day 0 to year 3.
declare function now_instant(): Temporal.Instant;
declare function now_time_zone_id(): string;
declare function now_plain_date(): Temporal.PlainDate;
declare function now_plain_date_time(): Temporal.PlainDateTime;
declare function now_plain_date_in_zone(zone: string): Temporal.PlainDate;
declare function now_plain_date_time_in_zone(zone: string): Temporal.PlainDateTime;
declare function instant_from_ms(ms: number): Temporal.Instant;
declare function instant_from(text: string): Temporal.Instant;
declare function instant_ms(instant: Temporal.Instant): number;
declare function instant_string(instant: Temporal.Instant): string;
declare function plain_date_from(text: string): Temporal.PlainDate;
declare function plain_date_from_fields(year: number, month: number, day: number, overflow: number): Temporal.PlainDate;
declare function plain_date_time_from(text: string): Temporal.PlainDateTime;
declare function plain_date_time_from_fields(year: number, month: number, day: number, hour: number, minute: number, second: number,
  millisecond: number, microsecond: number, nanosecond: number, overflow: number): Temporal.PlainDateTime;
declare function plain_date_add_calendar(date: Temporal.PlainDate, years: number, months: number, weeks: number, days: number, overflow: number): Temporal.PlainDate;
declare function plain_date_time_add_calendar(date: Temporal.PlainDateTime, years: number, months: number, weeks: number, days: number, overflow: number): Temporal.PlainDateTime;
declare function plain_date_epoch_days(date: Temporal.PlainDate): number;
declare function plain_date_until_part(start: Temporal.PlainDate, end: Temporal.PlainDate, unit: number, part: number): number;
declare function plain_date_part(date: Temporal.PlainDate, part: number): number;
declare function plain_date_time_part(date: Temporal.PlainDateTime, part: number): number;
declare function plain_date_string(date: Temporal.PlainDate): string;
declare function plain_date_time_string(date: Temporal.PlainDateTime): string;

function instantThis<T>(receiver: T): Temporal.Instant {
  if (instanceOf(receiver, "Temporal.Instant")) { return receiver; }
  throw new TypeError("Temporal.Instant method called on an incompatible receiver");
}
function plainDateThis<T>(receiver: T): Temporal.PlainDate {
  if (instanceOf(receiver, "Temporal.PlainDate")) { return receiver; }
  throw new TypeError("Temporal.PlainDate method called on an incompatible receiver");
}
function plainDateTimeThis<T>(receiver: T): Temporal.PlainDateTime {
  if (instanceOf(receiver, "Temporal.PlainDateTime")) { return receiver; }
  throw new TypeError("Temporal.PlainDateTime method called on an incompatible receiver");
}
function zoneName<Z>(zone: Z): string {
  if (typeof zone === "string") { return zone; }
  throw new TypeError("Temporal time zone must be a string");
}
/** Temporal `options`, which must be an object. */
function optionsObject<O>(options: O): O {
  if (typeof options === "object" && options !== null) { return options; }
  throw new TypeError("Temporal options must be an object");
}
/** The overflow of Temporal `options`: constrain unless they say reject. */
function overflowOf<O>(options: O): number {
  if (options === undefined) { return 1; }
  const { overflow } = optionsObject(options);
  if (overflow === undefined || overflow === "constrain") { return 1; }
  if (overflow === "reject") { return 0; }
  throw new RangeError("Temporal overflow must be constrain or reject");
}
/** A date field of a Temporal fields object, which must be present. */
function requiredField<V>(value: V): number {
  if (value === undefined) { throw new TypeError("Temporal fields object requires year, month, and day"); }
  return toNumber(value);
}
function optionalField<V>(value: V): number { return value === undefined ? 0 : toNumber(value); }
function fieldsObject<I>(item: I): I {
  if (typeof item === "object" && item !== null) { return item; }
  throw new TypeError("Temporal from expects an ISO string, a Temporal value, or { year, month, day }");
}
/** Years, months, weeks and days of a duration object times `sign`; time fields are unsupported. */
function durationOf<D>(duration: D, sign: number) {
  const { days, hours, microseconds, milliseconds, minutes, months, nanoseconds, seconds, weeks, years } = fieldsObject(duration);
  if (hours !== undefined || microseconds !== undefined || milliseconds !== undefined || minutes !== undefined
    || nanoseconds !== undefined || seconds !== undefined) {
    throw new RangeError("Temporal durations with time fields are not supported; use years, months, weeks, or days");
  }
  if (days === undefined && months === undefined && weeks === undefined && years === undefined) {
    throw new TypeError("Temporal durations require one of years, months, weeks, or days");
  }
  return { days: signed(days, sign), months: signed(months, sign), weeks: signed(weeks, sign), years: signed(years, sign) };
}
/** The `largestUnit` of until/since `options` as a unit code. */
function largestUnit<P>(options: P): number {
  if (options === undefined) { return 0; }
  const { largestUnit } = optionsObject(options);
  switch (largestUnit) {
    case undefined: case "auto": case "day": case "days": return 0;
    case "week": case "weeks": return 1;
    case "month": case "months": return 2;
    case "year": case "years": return 3;
  }
  throw new RangeError("Temporal largestUnit must be a day, week, month or year unit");
}
/** The duration from `start` to `end` in units up to `unit`, a code of [largestUnit]. */
function dateDuration(start: Temporal.PlainDate, end: Temporal.PlainDate, unit: number) {
  const days = plain_date_epoch_days(end) - plain_date_epoch_days(start);
  const sign = days < 0 ? -1 : days > 0 ? 1 : 0;
  const calendar = unit >= 2;
  return {
    blank: days === 0,
    days: calendar ? plain_date_until_part(start, end, unit, 3) : unit === 1 ? days % 7 + 0 : days,
    months: calendar ? plain_date_until_part(start, end, unit, 1) : 0,
    sign,
    weeks: calendar || unit !== 1 ? 0 : Math.trunc(days / 7) + 0,
    years: calendar ? plain_date_until_part(start, end, unit, 0) : 0,
  };
}
function signed<V>(value: V, sign: number): number { return value === undefined ? 0 : sign * toNumber(value); }
/** The `valueOf` of a Temporal prototype, which throws so that `<` and `+` do not compare. */
function noValueOf(name: string): number {
  throw new TypeError(`Do not use Temporal.${name}.prototype.valueOf; use Temporal.${name}.prototype.compare for comparison.`);
}

export function temporalNowInstant(): Temporal.Instant { return now_instant(); }
export function temporalNowTimeZoneId(): string { return now_time_zone_id(); }
export function temporalNowPlainDateISO<Z>(zone: Z): Temporal.PlainDate {
  return zone === undefined ? now_plain_date() : now_plain_date_in_zone(zoneName(zone));
}
export function temporalNowPlainDateTimeISO<Z>(zone: Z): Temporal.PlainDateTime {
  return zone === undefined ? now_plain_date_time() : now_plain_date_time_in_zone(zoneName(zone));
}
export function instantFrom<T>(item: T): Temporal.Instant {
  if (instanceOf(item, "Temporal.Instant")) { return item; }
  if (typeof item === "string") { return instant_from(item); }
  throw new TypeError("Temporal.Instant.from expects an ISO string");
}
export function instantFromEpochMilliseconds<T>(ms: T): Temporal.Instant { return instant_from_ms(toNumber(ms)); }
export function instantEpochMilliseconds(this: unknown): number { return instant_ms(instantThis(this)); }
export function instantToString(this: unknown): string { return instant_string(instantThis(this)); }
export function instantValueOf(this: unknown): number { return noValueOf("Instant"); }

export function plainDateFrom<I, O>(item: I, options: O): Temporal.PlainDate {
  const overflow = overflowOf(options);
  if (instanceOf(item, "Temporal.PlainDate")) { return item; }
  if (typeof item === "string") { return plain_date_from(item); }
  const { day, month, year } = fieldsObject(item);
  return plain_date_from_fields(requiredField(year), requiredField(month), requiredField(day), overflow);
}
export function plainDateCompare<A, B>(one: A, two: B): number {
  const days = plain_date_epoch_days(plainDateFrom(one, undefined)) - plain_date_epoch_days(plainDateFrom(two, undefined));
  return days < 0 ? -1 : days > 0 ? 1 : 0;
}
export function plainDateCalendarId(this: unknown): string { plainDateThis(this); return "iso8601"; }
export function plainDateYear(this: unknown): number { return plain_date_part(plainDateThis(this), 0); }
export function plainDateMonth(this: unknown): number { return plain_date_part(plainDateThis(this), 1); }
export function plainDateDay(this: unknown): number { return plain_date_part(plainDateThis(this), 2); }
export function plainDateDayOfWeek(this: unknown): number { return plain_date_part(plainDateThis(this), 9); }
export function plainDateToString(this: unknown): string { return plain_date_string(plainDateThis(this)); }
export function plainDateValueOf(this: unknown): number { return noValueOf("PlainDate"); }
export function plainDateEquals<O>(this: unknown, other: O): boolean {
  return plain_date_epoch_days(plainDateThis(this)) === plain_date_epoch_days(plainDateFrom(other, undefined));
}
export function plainDateUntil<O, P>(this: unknown, other: O, options: P) { return dateDuration(plainDateThis(this), plainDateFrom(other, undefined), largestUnit(options)); }
export function plainDateSince<O, P>(this: unknown, other: O, options: P) { return dateDuration(plainDateFrom(other, undefined), plainDateThis(this), largestUnit(options)); }
export function plainDateAdd<D, O>(this: unknown, duration: D, options: O): Temporal.PlainDate { return plainDateMove(plainDateThis(this), duration, options, 1); }
export function plainDateSubtract<D, O>(this: unknown, duration: D, options: O): Temporal.PlainDate { return plainDateMove(plainDateThis(this), duration, options, -1); }
function plainDateMove<D, O>(date: Temporal.PlainDate, duration: D, options: O, sign: number): Temporal.PlainDate {
  const { days, months, weeks, years } = durationOf(duration, sign);
  return plain_date_add_calendar(date, years, months, weeks, days, overflowOf(options));
}

export function plainDateTimeFrom<I, O>(item: I, options: O): Temporal.PlainDateTime {
  const overflow = overflowOf(options);
  if (instanceOf(item, "Temporal.PlainDateTime")) { return item; }
  if (typeof item === "string") { return plain_date_time_from(item); }
  const { day, hour, microsecond, millisecond, minute, month, nanosecond, second, year } = fieldsObject(item);
  return plain_date_time_from_fields(requiredField(year), requiredField(month), requiredField(day), optionalField(hour), optionalField(minute),
    optionalField(second), optionalField(millisecond), optionalField(microsecond), optionalField(nanosecond), overflow);
}
export function plainDateTimeCalendarId(this: unknown): string { plainDateTimeThis(this); return "iso8601"; }
export function plainDateTimeYear(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 0); }
export function plainDateTimeMonth(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 1); }
export function plainDateTimeDay(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 2); }
export function plainDateTimeHour(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 3); }
export function plainDateTimeMinute(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 4); }
export function plainDateTimeSecond(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 5); }
export function plainDateTimeMillisecond(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 6); }
export function plainDateTimeMicrosecond(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 7); }
export function plainDateTimeNanosecond(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 8); }
export function plainDateTimeDayOfWeek(this: unknown): number { return plain_date_time_part(plainDateTimeThis(this), 9); }
export function plainDateTimeToString(this: unknown): string { return plain_date_time_string(plainDateTimeThis(this)); }
export function plainDateTimeValueOf(this: unknown): number { return noValueOf("PlainDateTime"); }
export function plainDateTimeAdd<D, O>(this: unknown, duration: D, options: O): Temporal.PlainDateTime { return plainDateTimeMove(plainDateTimeThis(this), duration, options, 1); }
export function plainDateTimeSubtract<D, O>(this: unknown, duration: D, options: O): Temporal.PlainDateTime { return plainDateTimeMove(plainDateTimeThis(this), duration, options, -1); }
function plainDateTimeMove<D, O>(date: Temporal.PlainDateTime, duration: D, options: O, sign: number): Temporal.PlainDateTime {
  const { days, months, weeks, years } = durationOf(duration, sign);
  return plain_date_time_add_calendar(date, years, months, weeks, days, overflowOf(options));
}
