/** `new.target` is `Iterator` itself where the new object inherits its prototype directly. */
export function iteratorNew(this: unknown): unknown {
  if (json_get_prototype(this) === Iterator.prototype) { throw new TypeError("Abstract class Iterator not directly constructable"); }
  return this;
}
export function iteratorCall(): never { throw new TypeError("Constructor Iterator requires 'new'"); }

function iteratorObject(value: any, name: string): any {
  if (!isObject(value)) { throw new TypeError(name + " called on non-object"); }
  return value;
}
/** Closes the `iterator` whose method rejects an argument with `error`. */
function rejected<E>(iterator: any, error: E): never {
  try { closeSync(iterator); } catch {}
  throw error;
}
function iterableOf(iterator: any): any { return { [Symbol.iterator]: () => iterator }; }
/** The receiver of `Iterator.prototype[name]` as an iterable, once `callback` is a function. */
function visited(receiver: any, name: string, callback: unknown): any {
  const iterator = iteratorObject(receiver, "Iterator.prototype." + name);
  if (typeof callback !== "function") { rejected(iterator, notFunction(callback)); }
  return iterableOf(iterator);
}
/** GetIteratorFlattenable: an object without `Symbol.iterator` is an iterator itself. */
function flattenable(value: any, name: string): any {
  const method = iteratorObject(value, name)[Symbol.iterator];
  return method === undefined || method === null ? value : requireIterator(Reflect.apply(method, value, []));
}

type Helper = { state: IteratorState; from: number; to: number; name: string; callback: any };
/**
 * The values of the iterator `state` from the index `from` until `to`, passed through `callback`
 * as the helper `name` does. `startHelper` runs this to its first `yield`, so that a helper that
 * ends before its first step closes the iterator too.
 */
function* helped(helper: Helper): any {
  const { state, from, to, name, callback } = helper;
  let open = true;
  try {
    yield;
    for (let i = 0; i < to; i++) {
      open = false;
      if (stepIterator(state, 0) === Infinity) { return; }
      if (i < from) { continue; }
      const value = iteratorValue(state);
      open = true;
      const result = callback === undefined ? value : callback(value, i);
      if (name === "flatMap") {
        for (const item of iterableOf(flattenable(result, "Iterator.prototype.flatMap"))) { yield item; }
      } else if (name !== "filter") { yield result; } else if (result) { yield value; }
    }
    open = true;
  } catch (error) {
    if (open) { closeIterator(state, true); }
    open = false;
    throw error;
  } finally {
    if (open) {
      closeIterator(state, false);
      return;
    }
  }
}
function startHelper(iterable: any, from: number, to: number, name: string, callback: any): any {
  const helper: Helper = { state: openIterator(iterable, false), from, to, name, callback };
  const result = helped(helper);
  result.next();
  return result;
}
function mappedIterator(receiver: any, name: string, callback: any): any {
  return startHelper(visited(receiver, name, callback), 0, Infinity, name, callback);
}
export function iteratorMap(this: unknown, callback: any) { return mappedIterator(this, "map", callback); }
export function iteratorFilter(this: unknown, callback: any) { return mappedIterator(this, "filter", callback); }
export function iteratorFlatMap(this: unknown, callback: any) { return mappedIterator(this, "flatMap", callback); }
function slicedIterator(receiver: any, name: string, limit: unknown): any {
  const iterator = iteratorObject(receiver, "Iterator.prototype." + name);
  let count: number;
  try { count = Math.trunc(toNumber(limit)); } catch (error) { rejected(iterator, error); }
  if (!(count >= 0 && (count <= Number.MAX_SAFE_INTEGER || count === Infinity))) {
    rejected(iterator, new RangeError(shown(limit) + " must be positive"));
  }
  const drops = name === "drop";
  return startHelper(iterableOf(iterator), drops ? count : 0, drops ? Infinity : count, name, undefined);
}
export function iteratorTake(this: unknown, limit: unknown) { return slicedIterator(this, "take", limit); }
export function iteratorDrop(this: unknown, limit: unknown) { return slicedIterator(this, "drop", limit); }
export function iteratorConcat(...sources: unknown[]) {
  const iterables = sources.map((source: any) => {
    const method = callable(iteratorObject(source, "Iterator.concat")[Symbol.iterator]);
    return { [Symbol.iterator]: () => Reflect.apply(method, source, []) };
  });
  return startHelper(iterables, 0, Infinity, "flatMap", undefined);
}
export function iteratorFrom(source: unknown) {
  const iterator = flattenable(typeof source === "string" ? Object(source) : source, "Iterator.from");
  const next = iterator.next;
  if (json_has_prototype(iterator, Iterator.prototype)) { return iterator; }
  return {
    __proto__: Iterator.prototype,
    next: () => Reflect.apply(next, iterator, []),
    return() {
      const close = iterator.return;
      return close === undefined || close === null ? { value: undefined, done: true } : Reflect.apply(close, iterator, []);
    },
  };
}

export function iteratorReduce(this: unknown, callback: any, initial: unknown) {
  let started = arguments.length > 1;
  let result = initial;
  let i = 0;
  for (const value of visited(this, "reduce", callback)) {
    result = started ? callback(result, value, i) : value;
    started = true;
    i++;
  }
  if (!started) { throw new TypeError("Reduce of a done iterator with no initial value"); }
  return result;
}
export function iteratorToArray(this: unknown) {
  const iterable = iterableOf(iteratorObject(this, "Iterator.prototype.toArray"));
  return collect(openIterator(iterable, false), undefined, undefined, undefined);
}
export function iteratorForEach(this: unknown, callback: any): void {
  let i = 0;
  for (const value of visited(this, "forEach", callback)) { callback(value, i++); }
}
export function iteratorSome(this: unknown, callback: any): boolean {
  let i = 0;
  for (const value of visited(this, "some", callback)) { if (callback(value, i++)) { return true; } }
  return false;
}
export function iteratorEvery(this: unknown, callback: any): boolean {
  let i = 0;
  for (const value of visited(this, "every", callback)) { if (!callback(value, i++)) { return false; } }
  return true;
}
export function iteratorFind(this: unknown, callback: any) {
  let i = 0;
  for (const value of visited(this, "find", callback)) { if (callback(value, i++)) { return value; } }
  return undefined;
}
