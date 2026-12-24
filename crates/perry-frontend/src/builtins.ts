// The built-in functions that a dynamic value can reach, which rows of `engine/boundary/table.rs`
// name; the compiler appends this file to `runtime.ts`. A row's function runs as source code
// does, so its conversions call guest methods, while the `runtime.ts` functions it calls run as
// that module's do. Each ambient `json_` function is the perry-std intrinsic of that name.

declare function js_throw_reference_error_tdz(name: string): never;
declare function json_new_error(message: unknown, options: unknown, name: string): unknown;
declare function json_error_to_string(error: unknown): string;
declare function json_primitive_value(value: unknown): any;
declare function uint8_array_new(buffer: ArrayBuffer | undefined, offset: number, length: number | undefined): Uint8Array;
declare function bytes_new(length: number): Uint8Array;
declare function matchingArrayLayouts(...sources: unknown[]): boolean;
declare function appendArraySlot<T, V>(array: T, value: V): void;
declare function copyArraySlots(...sources: unknown[]): unknown[];
declare function representedAs<T>(value: unknown): boolean;
declare function bytes_from_array(values: number[]): Uint8Array;
declare function bytes_copy(source: Uint8Array): Uint8Array;
declare function bytes_from_buffer(source: ArrayBuffer): Uint8Array;
declare function json_is_finite(value: unknown): boolean;
declare function json_is_integer(value: unknown): boolean;
declare function json_is_nan(value: unknown): boolean;
declare function json_is_safe_integer(value: unknown): boolean;
declare function json_is_error(value: unknown): boolean;
declare function json_is_array(value: unknown): boolean;
declare function json_is_constructor(value: unknown): boolean;
declare function bytes_length(bytes: Uint8Array): number;
declare function bytes_offset(bytes: Uint8Array): number;
declare function bytes_buffer(bytes: Uint8Array): ArrayBuffer;
declare function bytes_to_base64(bytes: Uint8Array, url: boolean, omitPadding: boolean): string;
declare function bytes_from_base64(text: string, url: boolean, tail: string): Uint8Array;
declare function bytes_set_from_base64(bytes: Uint8Array, text: string, url: boolean, tail: string, counts: number[]): void;
declare function buffer_new(length: number): ArrayBuffer;
declare function json_is_view(value: unknown): boolean;
declare function json_has_brand(value: unknown, name: string): boolean;
declare function buffer_transfer(buffer: ArrayBuffer, size: number): ArrayBuffer;
declare function buffer_detached(buffer: ArrayBuffer): boolean;
declare function buffer_length(buffer: ArrayBuffer): number;
declare function data_view_new(buffer: ArrayBuffer, offset: number, length: number | undefined): DataView;
declare function data_view_buffer(view: DataView): ArrayBuffer;
declare function data_view_offset(view: DataView): number;
declare function data_view_length(view: DataView): number;
declare function json_typed_array_bytes(value: unknown): Uint8Array | undefined;
declare function nativeTypedArray(value: unknown): boolean;
declare function nativeArrayIterator(value: unknown): boolean;
declare function json_typed_array_range<A>(view: A, start: number, end: number, copyLength: number | undefined): A;
declare function json_typed_array_fill(view: unknown, value: number, start: number, end: number): void;
declare function json_typed_array_set_from(target: unknown, source: unknown, offset: number): void;
declare function json_typed_array_join(view: unknown, length: number, separator: string): string;
declare function json_typed_array_checked_length(view: unknown): number;
declare function json_is_typed_array(view: unknown): boolean;
declare function json_is_bigint_array(view: unknown): boolean;
declare function json_to_element_bigint(value: unknown): bigint;
declare function json_typed_array_bigint_fill(view: unknown, value: bigint, start: number, end: number): void;
declare function json_typed_array_length(value: unknown): number;
declare function json_bytes_to_string_tag(value: unknown): unknown;
declare function string_array_join(values: string[], separator: string): string;
/** Whether the types prove `value` an instance of the built-in class `name`, false for a dynamic value: a constant. */
declare function instanceOf<T>(value: T, name: string): boolean;
declare function json_array_push(array: unknown, items: unknown[]): number;
declare function json_descriptor(object: unknown, key: unknown): unknown;
declare function json_descriptors(object: unknown): unknown;
declare function json_names(object: unknown): string[];
declare function json_symbols(object: unknown): unknown;
declare function json_has_prototype(value: unknown, prototype: unknown): boolean;
declare function json_has_property(object: unknown, key: unknown, inherited: boolean): boolean;
declare function json_enumerable_property(object: unknown, key: unknown): boolean;
declare function json_create_with(prototype: unknown, properties: unknown): unknown;
declare function json_define_property(object: unknown, key: unknown, descriptor: unknown): unknown;
declare function json_define_properties(object: unknown, properties: unknown): unknown;
declare function json_bind(target: unknown, args: unknown[], prototype: unknown, length: number, name: string): unknown;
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
declare function json_arguments(items: unknown[]): unknown;
declare function json_array_construct(items: unknown[]): unknown;
declare function json_iter_begin(iterator: unknown): unknown;
declare function json_iter_advance(iterator: unknown, length: number): number;
declare function json_iter_next(iterator: unknown, done: unknown): unknown;
declare function json_collection_iter_next(iterator: unknown, done: unknown): unknown;
declare function string_from_code_point(point: number): string;
declare function string_surrogate(unit: number): string;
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

export function jsonParse(text: any, reviver: any): any {
  if (typeof reviver === "function") throw new TypeError("JSON revivers are not supported");
  return JSON.parse(String(text));
}

export function enqueueMicrotask(callback) {
  if (typeof callback !== "function") throw new TypeError("The callback must be a function");
  runMicrotask(callback);
}

async function runMicrotask(callback) {
  await 0;
  callback();
}

export function numberCall(...values: unknown[]): number { return values.length === 0 ? 0 : Number(values[0]); }
export function stringNew(...values: unknown[]): string { return values.length === 0 ? "" : text(values[0], []); }
export function booleanCall(value: unknown): boolean { return !!value; }
export function stringCall(...values: unknown[]): string { return values.length === 0 ? "" : String(values[0]); }
export function errorCall(message: unknown, options: unknown): unknown { return json_new_error(message === undefined ? undefined : text(message, []), options, "Error"); }
export function typeErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message === undefined ? undefined : text(message, []), options, "TypeError"); }
export function rangeErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message === undefined ? undefined : text(message, []), options, "RangeError"); }
export function referenceErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message === undefined ? undefined : text(message, []), options, "ReferenceError"); }
export function syntaxErrorCall(message: unknown, options: unknown): unknown { return json_new_error(message === undefined ? undefined : text(message, []), options, "SyntaxError"); }
export function objectCall(value: unknown): unknown { return Object(value); }
/** `Array` called with `items`; a subclass instance holds its prototype, so the array is a dynamic one. */
export function arrayCall(...items: unknown[]): unknown { return json_array_construct(items); }
export function uint8ArrayNew<T, O, L>(source: T, offset: O, length: L): Uint8Array {
  if (representedAs<number>(source)) { return bytes_new(source); }
  if (representedAs<Uint8Array>(source)) { return bytes_copy(source); }
  if (representedAs<number[]>(source) && nativeArrayIterator(source)) { return bytes_from_array(source); }
  if (representedAs<ArrayBuffer>(source) && offset === undefined && length === undefined) {
    return bytes_from_buffer(source);
  }
  return typedArrayNew(source, offset, length, 1, (b, o, n) => uint8_array_new(b, o, n));
}
export function bytesOfItems(...items: unknown[]): Uint8Array {
  return written(bytes_new(items.length), items, items.length, undefined, undefined);
}
export function bytesFrom<T, F, S>(source: T, map: F, self: S): Uint8Array {
  if (map === undefined && representedAs<number[]>(source) && nativeArrayIterator(source)) { return bytes_from_array(source); }
  return typedFrom(source, map, self, size => bytes_new(size));
}
export function uint8ArrayCall(): never { throw new TypeError("Constructor Uint8Array requires 'new'"); }

export function numberIsFinite(value: unknown): boolean { return json_is_finite(value); }
export function numberIsInteger(value: unknown): boolean { return json_is_integer(value); }
export function numberIsNaN(value: unknown): boolean { return json_is_nan(value); }
export function numberIsSafeInteger(value: unknown): boolean { return json_is_safe_integer(value); }
export function errorIsError(value: unknown): boolean { return json_is_error(value); }
export function arrayIsArray(value: unknown): boolean { return json_is_array(value); }
export function arrayFromCall(this: unknown, items: unknown, map: unknown, self: unknown): unknown { return arrayFrom(this, json_is_constructor(this), items, map, self); }
export function arrayOfCall(this: unknown, ...items: unknown[]): unknown { return arrayOf(this, json_is_constructor(this), items); }
export function typedArrayFromCall(this: unknown, source: unknown, map: unknown, self: unknown): unknown { return typedArrayFrom(this, json_is_constructor(this), source, map, self); }
export function typedArrayOfCall(this: unknown, ...items: unknown[]): unknown { return typedArrayOf(this, json_is_constructor(this), items); }
export function objectAssign(target: unknown, ...sources: unknown[]): unknown { return assign(target, sources); }
export function objectGetOwnPropertyDescriptor(object: unknown, key: unknown): unknown {
  return json_descriptor(object, object === null || object === undefined ? key : propertyKey(key));
}
export function objectGetOwnPropertyDescriptors(object: unknown): unknown { return json_descriptors(object); }
export function objectGetOwnPropertyNames(object: unknown): unknown { return json_names(object); }
export function objectGetOwnPropertySymbols(object: unknown): unknown { return json_symbols(object); }
export function objectHasOwn(object: unknown, key: unknown): boolean { return json_has_property(object, key, false); }
export function is(a: unknown, b: unknown): boolean { return Object.is(a, b); }
function checkFunctionSource(source: unknown[]) {
  if (source.length) throw new TypeError("Dynamic function compilation is not supported");
}
export function functionNew(...source: unknown[]) {
  checkFunctionSource(source);
  return function anonymous() {};
}
export function asyncFunctionNew(...source: unknown[]) {
  checkFunctionSource(source);
  return async function anonymous() {};
}
export function generatorFunctionNew(...source: unknown[]) {
  checkFunctionSource(source);
  return function* anonymous() {};
}
export function asyncGeneratorFunctionNew(...source: unknown[]) {
  checkFunctionSource(source);
  return async function* anonymous() {};
}
export function functionCall(this: unknown, receiver: unknown, ...args: unknown[]) {
  return Reflect.apply(this, receiver, args);
}
export function functionApply(this: unknown, receiver: unknown, list: unknown) {
  return Reflect.apply(this, receiver, argumentList(this, list == null ? [] : list));
}
export function functionBind(this: unknown, ...args: unknown[]) {
  if (typeof this !== "function") throw new TypeError("Bind must be called on a function");
  const prototype = json_get_prototype(this);
  let length = 0;
  if (json_has_property(this, "length", false)) {
    const n = this.length;
    if (typeof n === "number" && n > 0) {
      length = Math.max(0, Math.trunc(n) - Math.max(0, args.length - 1));
    }
  }
  const name = this.name;
  return json_bind(this, args, prototype, length, "bound " + (typeof name === "string" ? name : ""));
}

export function objectCreate(prototype: unknown, properties: unknown): unknown { return json_create_with(prototype, properties); }
export function objectDefineProperties(object: unknown, properties: unknown): unknown { return json_define_properties(object, properties); }
export function objectDefineProperty(object: unknown, key: unknown, descriptor: unknown): unknown { return json_define_property(object, key, descriptor); }
export function objectGetPrototypeOf(object: unknown): unknown { return json_get_prototype(object); }
export function objectSetPrototypeOf(object: unknown, prototype: unknown): unknown { return json_set_prototype(object, prototype); }
export function objectIsExtensible(object: unknown): boolean { return json_is_extensible(object); }
export function objectIsFrozen(object: unknown): boolean { return json_is_frozen(object); }
export function objectIsSealed(object: unknown): boolean { return json_is_sealed(object); }
declare function json_keys(object: unknown): string[];
export function keys<T>(object: T): string[] { return json_keys(object); }

export function entries<T>(object: T) {
  const result: [string, T[keyof T]][] = [];
  for (const key of Object.getOwnPropertyNames(object)) {
    if (json_enumerable_property(object, key)) { result.push([key, object[key]]); }
  }
  return result;
}

export function values<T>(object: T) {
  const result = [];
  for (const key of Object.getOwnPropertyNames(object)) {
    if (json_enumerable_property(object, key)) { result.push(object[key]); }
  }
  return result;
}

function codePointString(point: number): string {
  return point >= 0xd800 && point <= 0xdfff ? string_surrogate(point) : string_from_code_point(point);
}

export function fromCharCode<T>(...codes: T[]): string {
  let result = "";
  for (let i = 0; i < codes.length; i++) {
    const unit = toNumber(codes[i]) & 65535;
    result += codePointString(unit);
  }
  return result;
}

/**
 * String.fromCodePoint of `points`, each converted with ToNumber and range checked.
 */
export function fromCodePoint<T>(...points: T[]): string {
  let result = "";
  for (let i = 0; i < points.length; i++) {
    const point = toNumber(points[i]);
    if (!Number.isInteger(point) || point < 0 || point > 0x10ffff) {
      throw new RangeError("Invalid code point " + point);
    }
    result += codePointString(point);
  }
  return result;
}

/** `get [Symbol.species]` and an iterator's `[Symbol.iterator]`. */
export function receiverOf(this: unknown): unknown { return this; }
export function objectValueOf(this: unknown): unknown {
  const {} = this;
  return Object(this);
}
export function objectToString(this: unknown): string { const tag = toStringTag(this); return tag === undefined ? json_object_to_string(this) : tag; }
export function objectIsPrototypeOf(this: unknown, value: unknown): boolean {
  if (!isObject(value)) return false;
  const {} = this;
  return json_has_prototype(value, this);
}
export function objectHasOwnProperty(this: unknown, key: unknown): boolean { return json_has_property(this, key, false); }
export function objectPropertyIsEnumerable(this: unknown, key: unknown): boolean { return json_enumerable_property(this, key); }
export function errorPrototypeToString(this: unknown): string { return json_error_to_string(this); }
export function stringIteratorNext(this: unknown): unknown { return json_iter_next(this, "done"); }

/** The byte view a `%TypedArray%.prototype` method is called on, which Node's error names as `name`. */
function bytesThis<T>(receiver: T, name: string): Uint8Array {
  if (isUint8Array(receiver)) {
    return receiver;
  }
  return incompatibleCollection(receiver, name);
}

function typedArrayBytes<T>(receiver: T, member: string): Uint8Array {
  const view = json_typed_array_bytes(receiver);
  if (!nativeTypedArray(receiver) && view === undefined) { return incompatibleCollection(receiver, member); }
  return view;
}
export function bytesBuffer(this: unknown): ArrayBuffer { return bytes_buffer(typedArrayBytes(this, "get %TypedArray%.prototype.buffer")); }
export function bytesByteOffset(this: unknown): number { return bytes_offset(typedArrayBytes(this, "get TypedArray.prototype.byteOffset")); }
export function bytesByteLength(this: unknown): number { return bytes_length(typedArrayBytes(this, "get TypedArray.prototype.byteLength")); }
export function bytesLength(this: unknown): number {
  const length = json_typed_array_length(this);
  if (!nativeTypedArray(this) && length < 0) { return incompatibleCollection(this, "get TypedArray.prototype.length"); }
  return length;
}
function requireTypedArray<A>(view: A, member?: string): void {
  if (json_is_typed_array(view)) { return; }
  if (member !== undefined) { return incompatibleCollection(view, member); }
  throw new TypeError("this is not a typed array.");
}
export function bytesSlice<S, E>(this: unknown, start: S, end: E) {
  const count = checkedTypedLength(this, "%TypedArray%.prototype.slice");
  return json_typed_array_range(this, numberOr(start, 0), numberOr(end, Infinity), count);
}
export function bytesSubarray<S, E>(this: unknown, start: S, end: E) {
  requireTypedArray(this, "%TypedArray%.prototype.subarray");
  return json_typed_array_range(this, numberOr(start, 0), numberOr(end, Infinity), undefined);
}

export function bytesFill<V, S, E>(this: unknown, value: V, start: S, end: E) {
  checkedTypedLength(this);
  if (json_is_bigint_array(this)) {
    json_typed_array_bigint_fill(this, elementBigInt(value), numberOr(start, 0), numberOr(end, Infinity));
  } else {
    json_typed_array_fill(this, toNumber(value), numberOr(start, 0), numberOr(end, Infinity));
  }
  return this;
}
export function bytesSet<S, O>(this: unknown, source: S, offset: O): void {
  requireTypedArray(this);
  if (json_is_typed_array(source)) {
    json_typed_array_set_from(this, source, numberOr(offset, 0));
    return;
  }
  const at = integerOf(offset);
  if (at < 0) { throw new RangeError("offset is out of bounds"); }
  const capacity = json_typed_array_checked_length(this);
  const {} = source;
  const length = lengthOf(source);
  if (at + length > capacity) { throw new RangeError("offset is out of bounds"); }
  written(this, source, length, undefined, undefined, at);
}

function checkedTypedLength<T>(array: T, member?: string): number {
  requireTypedArray(array, member);
  return json_typed_array_checked_length(array);
}
export function bytesJoin<S>(this: unknown, separator: S): string {
  const count = checkedTypedLength(this, "%TypedArray%.prototype.join");
  return json_typed_array_join(this, count, textOr(separator, ","));
}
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

export function bufferNew(length): ArrayBuffer { return buffer_new(numberOr(length, 0)); }
export function bufferCall(): never { throw new TypeError("Constructor ArrayBuffer requires 'new'"); }
export function bufferIsView(value: unknown): boolean { return json_is_view(value); }

function bufferThis<T>(receiver: T, member: string): ArrayBuffer {
  return json_has_brand(receiver, "ArrayBuffer") ? receiver : incompatibleCollection(receiver, member);
}

export function bufferByteLength(this: unknown): number {
  return buffer_length(bufferThis(this, "get ArrayBuffer.prototype.byteLength"));
}

export function bufferDetached(this: unknown): boolean {
  return buffer_detached(bufferThis(this, "get ArrayBuffer.prototype.detached"));
}
export function bufferResizable(this: unknown): boolean {
  bufferThis(this, "get ArrayBuffer.prototype.resizable");
  return false;
}
export function bufferTransfer(this: unknown, length): ArrayBuffer {
  const buffer = bufferThis(this, "ArrayBuffer.prototype.transfer");
  return buffer_transfer(buffer, length === undefined ? buffer_length(buffer) : toNumber(length));
}
export function bufferSlice<S, E>(this: unknown, start: S, end: E): ArrayBuffer {
  const bytes = bytes_from_buffer(bufferThis(this, "ArrayBuffer.prototype.slice"));
  const first = numberOr(start, 0);
  const last = numberOr(end, Infinity);
  return bytes_buffer(json_typed_array_range(bytes, first, last, json_typed_array_checked_length(bytes)));
}

export function dataViewNew<B, O, L>(buffer: B, offset: O, length: L): DataView {
  if (!json_has_brand(buffer, "ArrayBuffer")) throw new TypeError("First argument to DataView constructor must be an ArrayBuffer");
  const start = viewIndex(offset);
  if (length === undefined) return data_view_new(buffer, start, undefined);
  if (representedAs<number>(length)) return data_view_new(buffer, start, length);
  if (buffer_detached(buffer)) throw new TypeError("Cannot use a detached ArrayBuffer");
  const remaining = buffer_length(buffer) - integerOf(start);
  if (remaining < 0) throw new RangeError(viewBoundsError());
  const size = integerOf(length);
  if (size < 0 || size > remaining) throw new RangeError(viewBoundsError());
  return data_view_new(buffer, start, size);
}
export function dataViewCall(): never { throw new TypeError("Constructor DataView requires 'new'"); }

function viewBoundsError(): string { return "Offset is outside the bounds of the DataView"; }

function viewThis<T>(receiver: T, name: string): DataView {
  return json_has_brand(receiver, "DataView") ? receiver : incompatibleCollection(receiver, name);
}

export function viewBuffer(this: unknown): ArrayBuffer { return data_view_buffer(viewThis(this, "get DataView.prototype.buffer")); }
export function viewByteLength(this: unknown): number { return data_view_length(viewThis(this, "get DataView.prototype.byteLength")); }
export function viewByteOffset(this: unknown): number { return data_view_offset(viewThis(this, "get DataView.prototype.byteOffset")); }
/** ToIndex rejects an invalid offset before a setter converts its value. */
function viewIndex<O>(offset: O): number {
  const index = numberOr(offset, 0);
  if (index <= -1 || index >= 9007199254740992) throw new RangeError(viewBoundsError());
  return index;
}

function primitiveThis(receiver: unknown, type: string, method: string): any {
  const value = json_primitive_value(receiver);
  if ((type === "Boolean" && typeof value === "boolean") ||
      (type === "Number" && typeof value === "number") ||
      (type === "String" && typeof value === "string") ||
      (type === "BigInt" && typeof value === "bigint") ||
      (type === "Symbol" && typeof value === "symbol")) return value;
  return wrongReceiver(type, method);
}

function wrongReceiver(type: string, method: string): never {
  throw new TypeError(type + ".prototype." + method + " requires that 'this' be a " + type);
}

export function booleanValueOf(this: unknown): boolean { return primitiveThis(this, "Boolean", "valueOf"); }
export function booleanToString(this: unknown): string { return primitiveThis(this, "Boolean", "toString") ? "true" : "false"; }

export function numberValueOf(this: unknown): number {
  return primitiveThis(this, "Number", "valueOf");
}

/** The radix of a `toString` call: an integer from 2 to 36. */
function radixOf<R>(radix: R): number {
  const value = Math.trunc(toNumber(radix));
  if (value >= 2 && value <= 36) { return value; }
  throw new RangeError("toString() radix argument must be between 2 and 36");
}

export function numberToString<R>(this: unknown, radix: R): string {
  const value = primitiveThis(this, "Number", "toString");
  return radix === undefined ? number_to_string(value) : number_to_string_radix(value, radixOf(radix));
}

export function numberToFixed<D>(this: unknown, digits: D): string {
  return number_to_fixed(primitiveThis(this, "Number", "toFixed"), toNumber(digits));
}

export function symbolValueOf(this: unknown): symbol { return primitiveThis(this, "Symbol", "valueOf"); }
export function symbolToPrimitive(this: unknown): symbol { return primitiveThis(this, "Symbol", "[Symbol.toPrimitive]"); }
export function symbolToString(this: unknown): string { return String(primitiveThis(this, "Symbol", "toString")); }

export function bigintValueOf(this: unknown): bigint { return primitiveThis(this, "BigInt", "valueOf"); }

export function bigintToString<R>(this: unknown, radix: R): string {
  const value = primitiveThis(this, "BigInt", "toString");
  return radix === undefined ? bigint_display(value) : bigint_to_string(value, radixOf(radix));
}

function bitCount<B>(bits: B): bigint {
  const count = integerOf(bits);
  if (count < 0 || count > 9007199254740991) {
    throw new RangeError("Invalid value: not (convertible to) a safe integer");
  }
  return BigInt(count);
}

export function bigintAsUintN<B, V>(bits: B, value: V): bigint {
  const count = bitCount(bits);
  const integer = elementBigInt(value);
  return integer >> count === 0n ? integer : integer & ((1n << count) - 1n);
}

export function bigintAsIntN<B, V>(bits: B, value: V): bigint {
  const count = bitCount(bits);
  const integer = elementBigInt(value);
  if (count === 0n) { return 0n; }
  const signs = integer >> (count - 1n);
  if (signs === 0n || signs === -1n) { return integer; }
  const sign = 1n << (count - 1n);
  return ((integer & ((sign << 1n) - 1n)) ^ sign) - sign;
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

export function stringValueOf(this: unknown): string { return primitiveThis(this, "String", "valueOf"); }
export function stringToString(this: unknown): string { return primitiveThis(this, "String", "toString"); }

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
