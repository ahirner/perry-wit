declare function json_has_brand(value: unknown, name: string): boolean;
declare function json_object_to_string_plain(value: unknown): string;

function incompatibleCollection<T>(receiver: T, member: string): never {
  const label = isObject(receiver) ? json_object_to_string_plain(receiver) : String(receiver);
  throw new TypeError("Method " + member + " called on incompatible receiver " + label);
}

export function initializeMap<I>(this: unknown, entries: I): void {
  if (entries === null || entries === undefined) { return; }
  for (const entry of entries) {
    if (!isObject(entry)) { throw new TypeError("Iterator value is not an entry object"); }
    const pair = entry!;
    this.set(pair[0], pair[1]);
  }
}

export function initializeSet<I>(this: unknown, items: I): void {
  if (items === null || items === undefined) { return; }
  for (const item of items) { this.add(item); }
}

export function mapGet<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.get"); }
  const entry = findEntry(collection_slot(this, 0), key);
  return entry === undefined ? undefined : entry[1];
}
export function mapHas<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.has"); }
  return findEntry(collection_slot(this, 0), key) !== undefined;
}
export function setHas<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.has"); }
  return setContains(this, key);
}

function setContains<S, K>(set: S, key: K): boolean {
  return findEntry(collection_slot(set, 0), key) !== undefined;
}
export function mapForEach<F, S>(this: unknown, callback: F, self: S): void {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.forEach"); }
  const visit = callable(callback);
  if (instanceOf(this, "Map")) {
    for (const [k, v] of this) { Reflect.apply(visit, self, [v, k, this]); }
    return;
  }
  const cursor = makeIterator(this, "MapEntries");
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const kv = step.value;
    Reflect.apply(visit, self, [kv[1], kv[0], this]);
  }
}

export function setForEach<F, S>(this: unknown, callback: F, self: S): void {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.forEach"); }
  const visit = callable(callback);
  if (instanceOf(this, "Set")) {
    for (const value of this) { Reflect.apply(visit, self, [value, value, this]); }
    return;
  }
  const cursor = makeIterator(this, "SetValues");
  for (let step = cursor.next(); !step.done; step = cursor.next()) {
    const value = step.value;
    Reflect.apply(visit, self, [value, value, this]);
  }
}

declare function makeIterator<T>(source: T, view: string): any;

function nativeIteratorNext<T>(iterator: T) {
  for (const value of iterator) { return { value, done: false }; }
  return { value: undefined, done: true };
}

function collectionIteratorNext<T>(iterator: T, brand: string) {
  if (!json_has_brand(iterator, brand)) { return incompatibleCollection(iterator, brand + ".prototype.next"); }
  return json_collection_iter_next(iterator, "done");
}

export function mapIteratorNext(this: unknown) {
  if (instanceOf(this, "Map Iterator")) { return nativeIteratorNext(this); }
  return collectionIteratorNext(this, "Map Iterator");
}

export function setIteratorNext(this: unknown) {
  if (instanceOf(this, "Set Iterator")) { return nativeIteratorNext(this); }
  return collectionIteratorNext(this, "Set Iterator");
}

export function mapKeys(this: unknown) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.keys"); }
  return makeIterator(this, "MapKeys");
}

export function mapValues(this: unknown) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.values"); }
  return makeIterator(this, "MapValues");
}

export function mapEntries(this: unknown) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.entries"); }
  return makeIterator(this, "MapEntries");
}

export function setValues(this: unknown) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.values"); }
  return makeIterator(this, "SetValues");
}

export function setEntries(this: unknown) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.entries"); }
  return makeIterator(this, "SetEntries");
}

export function arrayKeys(this: unknown) {
  objectThis(this, "keys");
  return makeIterator(this, "ArrayKeys");
}

export function arrayValues(this: unknown) {
  objectThis(this, "values");
  return makeIterator(this, "ArrayValues");
}

export function arrayEntries(this: unknown) {
  objectThis(this, "entries");
  return makeIterator(this, "ArrayEntries");
}

export function bytesKeys(this: unknown) {
  checkedTypedLength(this, "%TypedArray%.prototype.keys");
  return makeIterator(this, "ArrayKeys");
}

export function bytesValues(this: unknown) {
  checkedTypedLength(this, "%TypedArray%.prototype.values");
  return makeIterator(this, "ArrayValues");
}

export function bytesEntries(this: unknown) {
  checkedTypedLength(this, "%TypedArray%.prototype.entries");
  return makeIterator(this, "ArrayEntries");
}

declare function collection_slot(receiver: unknown, index: number): any;

function collectionSize<C>(collection: C): number {
  return +collection_slot(collection, 1);
}

export function mapSize(this: unknown): number {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "get Map.prototype.size"); }
  return collectionSize(this);
}
export function setSize(this: unknown): number {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "get Set.prototype.size"); }
  return collectionSize(this);
}

declare function set_collection_slot(receiver: unknown, index: number, value: unknown): void;

function clearCollection<C>(collection: C): void {
  const entries = collection_slot(collection, 0);
  entries.length = 0;
  set_collection_slot(collection, 1, 0);
  set_collection_slot(collection, 3, +collection_slot(collection, 3) + 1);
}
export function mapClear(this: unknown): void {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.clear"); }
  clearCollection(this);
}
export function setClear(this: unknown): void {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.clear"); }
  clearCollection(this);
}

declare function retire_collection_entry(entry: unknown): void;

function liveEntry<E>(entry: E): boolean {
  return entry.length === 4 ? !!entry[2] : !!entry[1];
}
function findEntry<R, K>(entries: R, key: K) {
  for (let i = 0; i < entries.length; i++) {
    const entry = entries[i];
    if (liveEntry(entry)) {
      const candidate = entry[0];
      if (candidate === key || (candidate !== candidate && key !== key)) { return entry; }
    }
  }
  return undefined;
}
declare function new_collection_entry(collection: unknown, key: unknown, value: unknown, sequence: number): any;

function canonicalKey<K>(key: K) {
  return typeof key === "number" && key === 0 ? 0 : key;
}

function appendEntry<C, R, K, V>(collection: C, entries: R, key: K, value: V): void {
  const sequence = +collection_slot(collection, 2);
  entries[entries.length] = new_collection_entry(collection, canonicalKey(key), value, sequence);
  set_collection_slot(collection, 2, sequence + 1);
  set_collection_slot(collection, 1, +collection_slot(collection, 1) + 1);
}

export function mapSet<K, V>(this: unknown, key: K, value: V) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.set"); }
  const entries = collection_slot(this, 0);
  const entry = findEntry(entries, key);
  if (entry !== undefined) { set_collection_slot(entry, 1, value); }
  else { appendEntry(this, entries, key, value); }
  return this;
}

export function setAdd<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.add"); }
  const entries = collection_slot(this, 0);
  if (findEntry(entries, key) === undefined) { appendEntry(this, entries, key, undefined); }
  return this;
}

function removeEntry<C, R, E>(collection: C, entries: R, entry: E): void {
  const live = +collection_slot(collection, 1) - 1;
  if (live === 0) { clearCollection(collection); return; }
  retire_collection_entry(entry);
  set_collection_slot(collection, 1, live);
  const dead = entries.length - live;
  if (dead >= 32 && dead >= live) {
    let write = 0;
    for (let read = 0; read < entries.length; read++) {
      const row = entries[read];
      if (liveEntry(row)) { entries[write++] = row; }
    }
    entries.length = write;
    set_collection_slot(collection, 3, +collection_slot(collection, 3) + 1);
  }
}
function deleteKey<C, K>(collection: C, key: K): boolean {
  const entries = collection_slot(collection, 0);
  const entry = findEntry(entries, key);
  if (entry === undefined) { return false; }
  removeEntry(collection, entries, entry);
  return true;
}
export function mapDelete<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.delete"); }
  return deleteKey(this, key);
}
export function setDelete<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.delete"); }
  return deleteKey(this, key);
}

declare function mapWithStorage<R>(rows: R): any;

function groupEntry<K, V>(key: K, value: V, sequence: number): [K, V[], boolean, number] {
  return [key, [value], true, sequence];
}

export function mapGroupBy<I, F>(items: I, callback: F) {
  if (items === null || items === undefined) { throw new TypeError("Map.groupBy called on null or undefined"); }
  if (typeof callback !== "function") {
    throw new TypeError((isObject(callback) ? "#<Object>" : String(callback)) + " is not a function");
  }
  if (typeof items !== "object" && typeof items !== "function" && typeof items !== "string") {
    const kind = typeof items;
    const value = kind === "number" || kind === "boolean" ? " " + String(items) : "";
    throw new TypeError(kind + value + " is not iterable (cannot read property Symbol(Symbol.iterator))");
  }
  const rows = [];
  let index = 0;
  for (const value of items) {
    const key = canonicalKey(callback(value, index++));
    const group = findEntry(rows, key);
    if (group === undefined) { rows.push(groupEntry(key, value, rows.length)); }
    else { group[1].push(value); }
  }
  return mapWithStorage(rows);
}

function setRecord<O>(other: O, method: string) {
  if (!isObject(other)) { throw new TypeError("Set.prototype." + method + " argument must be an object"); }
  const number = toNumber(other.size);
  if (number !== number) { throw new TypeError("The .size property is NaN"); }
  const size = Math.trunc(number);
  if (size < 0) { throw new RangeError("'" + size + "' is an invalid size"); }
  const has = other.has;
  if (typeof has !== "function") { throw new TypeError('string "has" is not a function'); }
  const keys = other.keys;
  if (typeof keys !== "function") { throw new TypeError('string "keys" is not a function'); }
  return { size, has, keys };
}

function unionBase<S>(source: S) {
  return new Set<unknown>(makeIterator(source, "SetValues"));
}

export function setUnion<O>(this: unknown, other: O) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.union"); }
  const record = setRecord(other, "union");
  const state = openWithMethod(other, record.keys);
  const result = unionBase(this);
  while (stepIterator(state, 0) !== Infinity) { result.add(iteratorValue(state)); }
  return result;
}

export function setIntersection<O>(this: unknown, other: O) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.intersection"); }
  const record = setRecord(other, "intersection");
  const result = new Set();
  if (collectionSize(this) <= record.size) {
    for (const value of makeIterator(this, "SetValues")) {
      if (Reflect.apply(record.has, other, [value])) { result.add(value); }
    }
  } else {
    const state = openWithMethod(other, record.keys);
    while (stepIterator(state, 0) !== Infinity) {
      const entry = findEntry(collection_slot(this, 0), iteratorValue(state));
      if (entry !== undefined) { result.add(entry[0]); }
    }
  }
  return result;
}

export function setDifference<O>(this: unknown, other: O) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.difference"); }
  const record = setRecord(other, "difference");
  const result = new Set(makeIterator(this, "SetValues"));
  if (collectionSize(this) <= record.size) {
    for (const value of result) {
      if (Reflect.apply(record.has, other, [value])) { result.delete(value); }
    }
  } else {
    const state = openWithMethod(other, record.keys);
    while (stepIterator(state, 0) !== Infinity) { result.delete(iteratorValue(state)); }
  }
  return result;
}

export function setSymmetricDifference<O>(this: unknown, other: O) {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.symmetricDifference"); }
  const record = setRecord(other, "symmetricDifference");
  const state = openWithMethod(other, record.keys);
  const result = unionBase(this);
  while (stepIterator(state, 0) !== Infinity) {
    const value = iteratorValue(state);
    if (setContains(this, value)) { result.delete(value); } else { result.add(value); }
  }
  return result;
}

export function setIsSubsetOf<O>(this: unknown, other: O): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.isSubsetOf"); }
  const record = setRecord(other, "isSubsetOf");
  if (collectionSize(this) > record.size) { return false; }
  for (const value of makeIterator(this, "SetValues")) {
    if (!Reflect.apply(record.has, other, [value])) { return false; }
  }
  return true;
}

export function setIsSupersetOf<O>(this: unknown, other: O): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.isSupersetOf"); }
  const record = setRecord(other, "isSupersetOf");
  if (collectionSize(this) < record.size) { return false; }
  const state = openWithMethod(other, record.keys);
  while (stepIterator(state, 0) !== Infinity) {
    if (!setContains(this, iteratorValue(state))) { closeIterator(state, false); return false; }
  }
  return true;
}

export function setIsDisjointFrom<O>(this: unknown, other: O): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.isDisjointFrom"); }
  const record = setRecord(other, "isDisjointFrom");
  if (collectionSize(this) <= record.size) {
    for (const value of makeIterator(this, "SetValues")) {
      if (Reflect.apply(record.has, other, [value])) { return false; }
    }
  } else {
    const state = openWithMethod(other, record.keys);
    while (stepIterator(state, 0) !== Infinity) {
      if (setContains(this, iteratorValue(state))) { closeIterator(state, false); return false; }
    }
  }
  return true;
}

declare function weak_has(receiver: unknown, key: unknown): boolean;
declare function weak_get(receiver: unknown, key: unknown): any;
declare function weak_set(receiver: unknown, key: unknown, value: unknown): void;
declare function weak_delete(receiver: unknown, key: unknown): boolean;

export function weakMapGet<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "WeakMap")) { return incompatibleCollection(this, "WeakMap.prototype.get"); }
  return weak_get(this, key);
}

export function weakMapSet<K, V>(this: unknown, key: K, value: V) {
  if (!json_has_brand(this, "WeakMap")) { return incompatibleCollection(this, "WeakMap.prototype.set"); }
  weak_set(this, key, value);
  return this;
}

export function weakMapDelete<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "WeakMap")) { return incompatibleCollection(this, "WeakMap.prototype.delete"); }
  return weak_delete(this, key);
}

export function weakMapHas<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "WeakMap")) { return incompatibleCollection(this, "WeakMap.prototype.has"); }
  return weak_has(this, key);
}

export function weakSetAdd<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "WeakSet")) { return incompatibleCollection(this, "WeakSet.prototype.add"); }
  weak_set(this, key, undefined);
  return this;
}

export function weakSetDelete<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "WeakSet")) { return incompatibleCollection(this, "WeakSet.prototype.delete"); }
  return weak_delete(this, key);
}

export function weakSetHas<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "WeakSet")) { return incompatibleCollection(this, "WeakSet.prototype.has"); }
  return weak_has(this, key);
}

declare function weak_ref_new(target: unknown, invalidTarget: string): WeakRef<object>;
declare function weak_ref_deref(receiver: unknown): any;

export function weakRefNew<T>(target: T) { return weak_ref_new(target, "WeakRef: invalid target"); }
export function weakRefCall(): never { throw new TypeError("Constructor WeakRef requires 'new'"); }

export function weakRefDeref(this: unknown) {
  if (!json_has_brand(this, "WeakRef")) { return incompatibleCollection(this, "WeakRef.prototype.deref"); }
  return weak_ref_deref(this);
}

declare function can_be_held_weakly(value: unknown): boolean;
declare function finalization_new(callback: unknown): FinalizationRegistry<unknown>;
declare function finalization_register(registry: unknown, target: unknown, held: unknown, token: unknown): void;
declare function finalization_unregister(registry: unknown, token: unknown): boolean;

export function finalizationRegistryNew(callback: unknown) {
  if (typeof callback !== "function") throw new TypeError("FinalizationRegistry: cleanup must be callable");
  return finalization_new(callback);
}
export function finalizationRegistryCall(): never {
  throw new TypeError("Constructor FinalizationRegistry requires 'new'");
}

function requireUnregisterToken(token: unknown): void {
  if (!can_be_held_weakly(token)) throw new TypeError("Invalid unregisterToken ('" + String(token) + "')");
}

export function finalizationRegister(this: unknown, target: unknown, held: unknown, token: unknown = undefined): void {
  if (!json_has_brand(this, "FinalizationRegistry")) {
    return incompatibleCollection(this, "FinalizationRegistry.prototype.register");
  }
  if (!can_be_held_weakly(target)) throw new TypeError("FinalizationRegistry.prototype.register: invalid target");
  if (target === held) throw new TypeError("FinalizationRegistry.prototype.register: target and holdings must not be same");
  if (token !== undefined) requireUnregisterToken(token);
  finalization_register(this, target, held, token);
}

export function finalizationUnregister(this: unknown, token: unknown): boolean {
  if (!json_has_brand(this, "FinalizationRegistry")) {
    return incompatibleCollection(this, "FinalizationRegistry.prototype.unregister");
  }
  requireUnregisterToken(token);
  return finalization_unregister(this, token);
}
