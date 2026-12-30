export function arrayPush<T = unknown, F extends T = never, V extends T = never>(this: T[], first: F, ...items: V[]): number {
  if (matchingArrayLayouts(this)) {
    if (arguments.length === 0) { return this.length; }
    appendArraySlot(this, first);
    if (arguments.length > 1) {
      for (let i = 0; i < items.length; i++) { appendArraySlot(this, items[i]); }
    }
    return this.length;
  }
  if (arguments.length === 0) { return json_array_push(this, []); }
  return json_array_push(this, [first, ...items]);
}
function joinArray<A, S>(array: A, separator: S): string {
  if (separator === undefined || typeof separator === "string") {
    const between = separator === undefined ? "," : separator;
    if (representedAs<string[]>(array)) { return string_array_join(array, between); }
    if (matchingArrayLayouts(array)) { return joinElements(array, array.length, between, []); }
  }
  return join(array, separator);
}
export function arrayJoin<S>(this: unknown, separator: S): string { return joinArray(this, separator); }
export function arrayToString(this: unknown): string {
  return json_is_typed_array(this) ? json_typed_array_join(this, json_typed_array_checked_length(this), ",") : joinArray(this, undefined);
}
/** The receiver of the `Array.prototype` method `name`, which ToObject rejects when absent. */
function objectThis<T>(receiver: T, name: string) {
  if (receiver === undefined || receiver === null) {
    throw new TypeError("Array.prototype." + name + " called on null or undefined");
  }
  return typeof receiver === "object" || typeof receiver === "function" ? receiver : Object(receiver);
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
function sliceBound<V>(value: V, length: number): number {
  return Math.min(searchStart(value, length), length);
}
function copyRange<A>(array: A, from: number, until: number) {
  if (!matchingArrayLayouts(array)) { checkArrayLengthLimit(until - from); }
  const result = [];
  let count = 0;
  for (let i = from; i < until; i++) {
    if (i in array) {
      const value = array[i];
      result[count] = value;
    }
    count++;
  }
  result.length = count;
  return result;
}
export function arraySlice<S, E>(this: unknown, start: S, end: E) {
  const array = objectThis(this, "slice");
  const length = lengthOf(array);
  const from = sliceBound(start, length);
  const until = end === undefined ? length : sliceBound(end, length);
  return copyRange(array, from, until);
}
function concatSpread<R, A>(result: R, array: A, count: number): number {
  const length = lengthOf(array);
  if (count + length > 9007199254740991) { throw new TypeError("Invalid array length"); }
  for (let i = 0; i < length; i++) {
    if (i in array) {
      const element = array[i];
      result[count] = element;
    }
    count++;
  }
  return count;
}
function concatItem<R, V>(result: R, value: V, count: number): number {
  if (matchingArrayLayouts(value)) { return concatSpread(result, value, count); }
  if ((typeof value === "object" && value !== null) || typeof value === "function") {
    const object: unknown = value;
    const spread = object[Symbol.isConcatSpreadable];
    if (spread === undefined ? Array.isArray(value) : spread) {
      return concatSpread(result, object, count);
    }
  }
  if (count >= 9007199254740991) { throw new TypeError("Invalid array length"); }
  result[count] = value;
  return count + 1;
}
export function arrayConcat<T = unknown, F extends T | T[] | undefined = undefined, V extends T | T[] = never>(this: T[], first: F, ...items: V[]) {
  if (matchingArrayLayouts(this)) {
    if (arguments.length === 0) { return copyArraySlots(this); }
    if (matchingArrayLayouts(this, first) && arguments.length === 1) { return copyArraySlots(this, first); }
  }
  const result = [];
  let count = concatItem(result, objectThis(this, "concat"), 0);
  if (arguments.length > 0) { count = concatItem(result, first, count); }
  if (arguments.length > 1) {
    for (let i = 0; i < items.length; i++) {
      if (i in items) {
        const item = items[i];
        count = concatItem(result, item, count);
      }
    }
  }
  result.length = count;
  return result;
}
export function arrayFill<V, S, E>(this: unknown, value: V, start: S, end: E) {
  const array = objectThis(this, "fill");
  const length = lengthOf(array);
  const from = sliceBound(start, length);
  const until = end === undefined ? length : sliceBound(end, length);
  for (let i = from; i < until; i++) { array[i] = value; }
  return array;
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
  const length = lengthOf(array);
  checkArrayLengthLimit(length);
  const result = [];
  for (let i = length - 1; i >= 0; i--) { result.push(array[i]); }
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
function sortValues<T, F>(values: T[], compare: F): void {
  for (let i = 1; i < values.length; i++) {
    const value: T = values[i];
    let j = i;
    while (j > 0) {
      const previous: T = values[j - 1];
      if (value === undefined || (previous !== undefined && !(typeof compare === "function"
        ? toNumber(compare(previous, value)) > 0
        : text(previous, []) > text(value, [])))) { break; }
      values[j] = previous;
      j--;
    }
    values[j] = value;
  }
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
  const values = [];
  for (let i = 0; i < length; i++) {
    if (i in array) {
      const value = array[i];
      values.push(value);
    }
  }
  sortValues(values, compare);
  let i = 0;
  for (; i < values.length; i++) {
    if (i in values) {
      const value = values[i];
      array[i] = value;
    }
  }
  for (; i < length; i++) { delete array[i]; }
  return array;
}
export function arrayToSorted<F>(this: unknown, compare: F) {
  const array = sortReceiver(this, compare, "toSorted");
  const values = [];
  if (matchingArrayLayouts(array)) {
    for (const value of array) { values.push(value); }
  } else {
    const length = lengthOf(array);
    checkArrayLengthLimit(length);
    for (let i = 0; i < length; i++) { values.push(array[i]); }
  }
  sortValues(values, compare);
  return values;
}
export function arrayFind<F, S>(this: unknown, predicate: F, self: S) {
  const array = objectThis(this, "find");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    const value = array[i];
    if (Reflect.apply(test, self, [value, i, array])) { return value; }
  }
  return undefined;
}
export function arrayFindLast<F, S>(this: unknown, predicate: F, self: S) {
  const array = objectThis(this, "findLast");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = length - 1; i >= 0; i--) {
    const value = array[i];
    if (Reflect.apply(test, self, [value, i, array])) { return value; }
  }
  return undefined;
}
export function arrayFindIndex<F, S>(this: unknown, predicate: F, self: S): number {
  const array = objectThis(this, "findIndex");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    if (Reflect.apply(test, self, [array[i], i, array])) { return i; }
  }
  return -1;
}
export function arrayFindLastIndex<F, S>(this: unknown, predicate: F, self: S): number {
  const array = objectThis(this, "findLastIndex");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = length - 1; i >= 0; i--) {
    if (Reflect.apply(test, self, [array[i], i, array])) { return i; }
  }
  return -1;
}
export function arrayMap<F, S>(this: unknown, callback: F, self: S) {
  const array = objectThis(this, "map");
  const length = lengthOf(array);
  const visit = callable(callback);
  const result = [];
  result.length = length;
  for (let i = 0; i < length; i++) {
    if (i in array) {
      const value = array[i];
      result[i] = Reflect.apply(visit, self, [value, i, array]);
    }
  }
  return result;
}
export function arrayFilter<F, S>(this: unknown, callback: F, self: S) {
  const array = objectThis(this, "filter");
  const length = lengthOf(array);
  const visit = callable(callback);
  const result = [];
  for (let i = 0; i < length; i++) {
    if (i in array) {
      const value = array[i];
      if (Reflect.apply(visit, self, [value, i, array])) { result.push(value); }
    }
  }
  return result;
}
export function arrayFlatMap<F, S>(this: unknown, callback: F, self: S) {
  const array = objectThis(this, "flatMap");
  const length = lengthOf(array);
  const visit = callable(callback);
  const result = [];
  for (let i = 0; i < length; i++) {
    if (i in array) {
      const value = Reflect.apply(visit, self, [array[i], i, array]);
      if (Array.isArray(value)) {
        const count = value.length;
        for (let j = 0; j < count; j++) {
          if (j in value) { result.push(value[j]); }
        }
      } else {
        result.push(value);
      }
    }
  }
  return result;
}
export function arrayForEach<F, S>(this: unknown, callback: F, self: S): void {
  const array = objectThis(this, "forEach");
  forEachElement(array, callback, self, lengthOf(array), false);
}
export function typedForEach<F, S>(this: unknown, callback: F, self: S): void {
  forEachElement(this, callback, self, checkedTypedLength(this), true);
}
function forEachElement<A, F, S>(array: A, callback: F, self: S, length: number, dense: boolean): void {
  const visit = callable(callback);
  for (let i = 0; i < length; i++) {
    if (dense || i in array) { Reflect.apply(visit, self, [array[i], i, array]); }
  }
}
export function arraySome<F, S>(this: unknown, predicate: F, self: S): boolean {
  const array = objectThis(this, "some");
  const length = lengthOf(array);
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    if (i in array && Reflect.apply(test, self, [array[i], i, array])) { return true; }
  }
  return false;
}
export function arrayEvery<F, S>(this: unknown, predicate: F, self: S): boolean {
  const array = objectThis(this, "every");
  return everyElement(array, predicate, self, lengthOf(array), false);
}
export function bytesEvery<F, S>(this: unknown, predicate: F, self: S): boolean {
  return everyElement(this, predicate, self, checkedTypedLength(this), true);
}
function everyElement<A, F, S>(array: A, predicate: F, self: S, length: number, dense: boolean): boolean {
  const test = callable(predicate);
  for (let i = 0; i < length; i++) {
    if ((dense || i in array) && !Reflect.apply(test, self, [array[i], i, array])) { return false; }
  }
  return true;
}
export function arrayIteratorNext(this: unknown) { if (instanceOf(this, "Array Iterator")) { return nativeIteratorNext(this); } const source = json_iter_begin(this); return arrayIterValue(source, json_iter_advance(this, arrayIterLength(source))); }

function foldFrom<A, F, V>(array: A, visit: F, seed: V, index: number, step: number, length: number) {
  let accumulator;
  accumulator = seed;
  for (; index >= 0 && index < length; index += step) {
    if (index in array) {
      const value = array[index];
      accumulator = visit(accumulator, value, index, array);
    }
  }
  return accumulator;
}
function foldElements<A, F, V = undefined>(array: A, callback: F, step: number, seed?: V) {
  const length = lengthOf(array);
  const visit = callable(callback);
  let index = step < 0 ? length - 1 : 0;
  if (arguments.length > 3) { return foldFrom(array, visit, seed, index, step, length); }
  for (; index >= 0 && index < length; index += step) {
    if (index in array) {
      const first = array[index];
      return foldFrom(array, visit, first, index + step, step, length);
    }
  }
  throw new TypeError("Reduce of empty array with no initial value");
}
export function arrayReduce<F, V>(this: unknown, callback: F, initial: V) {
  const array = objectThis(this, "reduce");
  return arguments.length > 1 ? foldElements(array, callback, 1, initial) : foldElements(array, callback, 1);
}
export function arrayReduceRight<F, V>(this: unknown, callback: F, initial: V) {
  const array = objectThis(this, "reduceRight");
  return arguments.length > 1 ? foldElements(array, callback, -1, initial) : foldElements(array, callback, -1);
}
export function arrayWith<I, V>(this: unknown, index: I, value: V) {
  const array = objectThis(this, "with");
  const length = lengthOf(array);
  const relative = integerOf(index);
  const position = relative >= 0 ? relative : length + relative;
  if (position < 0 || position >= length) { throw new RangeError("Invalid index : " + relative); }
  checkArrayLengthLimit(length);
  const result = [];
  for (let i = 0; i < length; i++) { result.push(i === position ? value : array[i]); }
  return result;
}
function moveIndex<A>(array: A, from: number, to: number) {
  if (from in array) {
    const value = array[from];
    array[to] = value;
  } else { delete array[to]; }
}
export function arrayPop(this: unknown) {
  const array = objectThis(this, "pop");
  const length = lengthOf(array);
  if (length === 0) { array.length = 0; return undefined; }
  const last = length - 1;
  const value = array[last];
  delete array[last];
  array.length = last;
  return value;
}
export function arrayShift(this: unknown) {
  const array = objectThis(this, "shift");
  const length = lengthOf(array);
  if (length === 0) { array.length = 0; return undefined; }
  const first = array[0];
  moveSuffix(array, 1, length, -1);
  array.length = length - 1;
  return first;
}
function moveSuffix<A>(array: A, first: number, length: number, delta: number): void {
  if (delta < 0) {
    for (let i = first; i < length; i++) { moveIndex(array, i, i + delta); }
    for (let i = length - 1; i >= length + delta; i--) { delete array[i]; }
  } else if (delta > 0) {
    for (let i = length - 1; i >= first; i--) { moveIndex(array, i, i + delta); }
  }
}
function replacementLength(length: number, removed: number, count: number): number {
  const size = length - removed + count;
  if (size > 9007199254740991) { throw new TypeError("Invalid array length"); }
  return size;
}
function replaceRange<A, V>(array: A, length: number, from: number, removed: number, items: V[], size: number): void {
  moveSuffix(array, from + removed, length, size - length);
  for (let i = 0; i < items.length; i++) { array[from + i] = items[i]; }
  array.length = size;
}
export function arrayUnshift<T = unknown, V extends T = never>(this: T[], ...items: V[]): number {
  const array = objectThis(this, "unshift");
  const length = lengthOf(array);
  const size = replacementLength(length, 0, items.length);
  replaceRange(array, length, 0, 0, items, size);
  return size;
}
export function arrayToSpliced<S, D, T, V>(this: T[], start: S, deleteCount: D, ...items: V[]) {
  const array = objectThis(this, "toSpliced");
  const length = lengthOf(array);
  const from = sliceBound(start, length);
  const removed = arguments.length === 0 ? 0 : arguments.length === 1 ? length - from
    : Math.min(Math.max(integerOf(deleteCount), 0), length - from);
  const size = replacementLength(length, removed, items.length);
  if (size > 4294967295) { throw new RangeError("Invalid array length"); }
  const result = [];
  for (let i = 0; i < from; i++) { result.push(array[i]); }
  for (let i = 0; i < items.length; i++) { result.push(items[i]); }
  for (let i = from + removed; i < length; i++) { result.push(array[i]); }
  return result;
}
export function arraySplice<S, D, T = unknown, V extends T = never>(this: T[], start: S, deleteCount: D, ...items: V[]) {
  const array = objectThis(this, "splice");
  const length = lengthOf(array);
  const from = sliceBound(start, length);
  const removed = arguments.length === 0 ? 0 : arguments.length === 1 ? length - from
    : Math.min(Math.max(integerOf(deleteCount), 0), length - from);
  const size = replacementLength(length, removed, items.length);
  const result = copyRange(array, from, from + removed);
  replaceRange(array, length, from, removed, items, size);
  return result;
}
function flattenInto<A, R>(array: A, length: number, result: R, depth: number): void {
  for (let i = 0; i < length; i++) {
    if (i in array) {
      const value = array[i];
      if (Array.isArray(value)) {
        if (depth > 0) { flattenInto(value, lengthOf(value), result, depth - 1); continue; }
      }
      result.push(value);
    }
  }
}
export function arrayFlat<D>(this: unknown, depth: D) {
  const array = objectThis(this, "flat");
  const length = lengthOf(array);
  const result = [];
  flattenInto(array, length, result, depth === undefined ? 1 : integerOf(depth));
  return result;
}
