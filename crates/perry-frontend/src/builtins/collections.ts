declare function json_has_brand(value: unknown, name: string): boolean;

function incompatibleCollection<T>(receiver: T, member: string): never {
  throw new TypeError("Method " + member + " called on incompatible receiver " + shown(receiver));
}

export function mapGet<K>(this: unknown, key: K) {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.get"); }
  for (const [candidate, value] of this) {
    if (candidate === key || (candidate !== candidate && key !== key)) { return value; }
  }
  return undefined;
}
export function mapHas<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.has"); }
  for (const [candidate] of this) {
    if (candidate === key || (candidate !== candidate && key !== key)) { return true; }
  }
  return false;
}
export function setHas<K>(this: unknown, key: K): boolean {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.has"); }
  for (const candidate of this) {
    if (candidate === key || (candidate !== candidate && key !== key)) { return true; }
  }
  return false;
}
export function mapForEach<F, S>(this: unknown, callback: F, self: S): void {
  if (!json_has_brand(this, "Map")) { return incompatibleCollection(this, "Map.prototype.forEach"); }
  const visit = callable(callback);
  for (const [key, value] of this) { Reflect.apply(visit, self, [value, key, this]); }
}

export function setForEach<F, S>(this: unknown, callback: F, self: S): void {
  if (!json_has_brand(this, "Set")) { return incompatibleCollection(this, "Set.prototype.forEach"); }
  const visit = callable(callback);
  for (const value of this) { Reflect.apply(visit, self, [value, value, this]); }
}
