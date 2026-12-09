declare function json_has_brand(value: unknown, name: string): boolean;

function incompatibleCollection<T>(receiver: T, member: string): never {
  throw new TypeError("Method " + member + " called on incompatible receiver " + shown(receiver));
}

export function mapGet<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.get"); }
  const cursor = makeIterator(this, "entries", false);
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const [candidate, value] = step.value;
    if (candidate === key || (candidate !== candidate && key !== key)) { return value; }
  }
  return undefined;
}
export function mapHas<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.has"); }
  const cursor = makeIterator(this, "entries", false);
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const [candidate] = step.value;
    if (candidate === key || (candidate !== candidate && key !== key)) { return true; }
  }
  return false;
}
export function setHas<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.has"); }
  const cursor = makeIterator(this, "values", false);
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const candidate = step.value;
    if (candidate === key || (candidate !== candidate && key !== key)) { return true; }
  }
  return false;
}
export function mapForEach<F, S>(this: unknown, callback: F, self: S): void {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.forEach"); }
  const visit = callable(callback);
  const cursor = makeIterator(this, "entries", false);
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const [key, value] = step.value;
    Reflect.apply(visit, self, [value, key, this]);
  }
}

export function setForEach<F, S>(this: unknown, callback: F, self: S): void {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.forEach"); }
  const visit = callable(callback);
  const cursor = makeIterator(this, "values", false);
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const value = step.value;
    Reflect.apply(visit, self, [value, value, this]);
  }
}

declare function makeIterator<T>(source: T, projection: string, array: boolean): any;

function nativeIteratorNext<T>(iterator: T) {
  for (const value of iterator) { return { value, done: false }; }
  return { value: undefined, done: true };
}

export function mapKeys(this: unknown) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.keys"); }
  return makeIterator(this, "keys", false);
}

export function mapValues(this: unknown) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.values"); }
  return makeIterator(this, "values", false);
}

export function mapEntries(this: unknown) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.entries"); }
  return makeIterator(this, "entries", false);
}

export function setValues(this: unknown) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.values"); }
  return makeIterator(this, "values", false);
}

export function setEntries(this: unknown) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.entries"); }
  return makeIterator(this, "entries", false);
}

export function arrayKeys(this: unknown) {
  objectThis(this, "keys");
  return makeIterator(this, "keys", true);
}

export function arrayValues(this: unknown) {
  objectThis(this, "values");
  return makeIterator(this, "values", true);
}

export function arrayEntries(this: unknown) {
  objectThis(this, "entries");
  return makeIterator(this, "entries", true);
}

export function bytesKeys(this: unknown) {
  bytesThis(this, "%TypedArray%.prototype.keys");
  return makeIterator(this, "keys", true);
}

export function bytesValues(this: unknown) {
  bytesThis(this, "%TypedArray%.prototype.values");
  return makeIterator(this, "values", true);
}

export function bytesEntries(this: unknown) {
  bytesThis(this, "%TypedArray%.prototype.entries");
  return makeIterator(this, "entries", true);
}
