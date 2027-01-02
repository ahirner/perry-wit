// ECMAScript operations that invoke guest methods, accessors or callbacks.
//
// Ambient intrinsics and built-in operations inside this module supply the native operations.
// Reflect.apply calls a guest function without reading its "call" property.

import { isUint8Array } from "node:util/types";

function requireGlobal(name: string): void {
  if (!(name in globalThis)) throw new ReferenceError(name + " is not defined");
}

export function indirectEval(value: any): any {
  if (typeof value !== "string") return value;
  const error: any = new Error("Dynamic evaluation is unavailable");
  error.name = "EvalError";
  throw error;
}

export function globalBinding(name: string, required: unknown = true): any {
  if (required) requireGlobal(name);
  return globalThis[name];
}

export function assignGlobal(name: string, value: unknown): any {
  requireGlobal(name);
  return globalThis[name] = value;
}

export function reassignGlobal(name: string): any {
  return assignGlobal(name, globalBinding(name));
}

export function updateGlobal(name: string, increment: boolean, prefix: boolean): any {
  requireGlobal(name);
  if (increment) return prefix ? ++globalThis[name] : globalThis[name]++;
  return prefix ? --globalThis[name] : globalThis[name]--;
}

/** Whether `value` is an object, as ECMAScript's Type(value) is Object. */
export function isObject<T>(value: T) {
  return (typeof value === "object" && value !== null) || typeof value === "function";
}

export function runFinalizers(): void {
  for (let job = finalization_next(undefined); job !== undefined; job = finalization_next(job)) {
    const callback = job[0];
    try {
      callback(job[1]);
    } catch {
      // The host isolates each cleanup exception from the export and later jobs.
    }
  }
}


export function promiseCall() {
  throw new TypeError("Promise constructor requires 'new'");
}

export function promiseNew(executor: any) {
  return new Promise<unknown>(executor);
}

function promiseCapability(ctor: any) {
  let resolve: any;
  let reject: any;
  const promise = new ctor((ok: any, fail: any) => {
    if (resolve !== undefined || reject !== undefined) throw new TypeError("Promise capability already initialized");
    resolve = ok;
    reject = fail;
  });
  if (typeof resolve !== "function" || typeof reject !== "function") throw new TypeError("Invalid promise capability");
  return { promise, resolve, reject };
}

export function promiseWithResolversCall(this: any) { return promiseCapability(this); }
export function promiseWithResolvers<T>() {
  let resolve!: (value: T | PromiseLike<T>) => void;
  let reject!: (reason?: unknown) => void;
  const promise = new Promise<T>((ok, fail) => { resolve = ok; reject = fail; });
  return { promise, resolve, reject };
}

export function promiseResolveCall(this: any, value: any) {
  if (!isObject(this)) throw new TypeError("Promise.resolve requires an object receiver");
  if (json_promise_origin(value) !== undefined && value.constructor === this) return value;
  const { promise, resolve } = promiseCapability(this);
  resolve(value);
  return promise;
}

export function promiseRejectCall(this: any, reason: any) {
  const { promise, reject } = promiseCapability(this);
  reject(reason);
  return promise;
}

export function promiseAllCall(this: any, values: unknown) {
  return collectPromises(this, values, false);
}

export function promiseRaceCall(this: any, values: unknown) {
  return race(this, values);
}

export function promiseAllSettledCall(this: any, values: unknown) {
  return collectPromises(this, values, true);
}

export function promiseAll(values: unknown) {
  return collectPromises(Promise, values, false);
}

export function promiseRace(values: unknown) {
  return race(Promise, values);
}

export function promiseAllSettled(values: unknown) {
  return collectPromises(Promise, values, true);
}

function resolveMethod(ctor: any) {
  const adopt = ctor.resolve;
  if (typeof adopt !== "function") throw new TypeError("Promise resolve is not callable");
  return adopt;
}

function race(ctor: any, values: any) {
  const { promise, resolve, reject } = promiseCapability(ctor);
  try {
    const adopt = resolveMethod(ctor);
    for (const value of values) {
      Reflect.apply(adopt, ctor, [value]).then(resolve, reject);
    }
  } catch (error) {
    reject(error);
  }
  return promise;
}

function collectPromises(ctor: any, values: any, settled: boolean) {
  const { promise, resolve, reject } = promiseCapability(ctor);
  try {
    const adopt = resolveMethod(ctor);
    let remaining = 1;
    const output: unknown[] = [];
    for (const value of values) {
      const next = Reflect.apply(adopt, ctor, [value]);
      const index = output.length;
      output.push(undefined);
      remaining++;
      let called = false;
      const complete = (item: any) => {
        if (called) return;
        called = true;
        output[index] = item;
        if (--remaining === 0) resolve(output);
      };
      if (!settled) next.then(complete, reject);
      else next.then(
        (value: any) => complete({ status: "fulfilled", value }),
        (reason: any) => complete({ status: "rejected", reason }),
      );
    }
    if (--remaining === 0) resolve(output);
  } catch (error) {
    reject(error);
  }
  return promise;
}

export function promiseResolve(value: any): any {
  return json_promise_origin(value) === undefined ? assimilateThenable(value) : value;
}

export function promiseThen(this: any, fulfilled, rejected) {
  if (json_promise_origin(this) === undefined) throw new TypeError("Expected a Promise");
  return react(this, fulfilled, rejected);
}

async function react(input, fulfilled, rejected) {
  let value;
  try {
    value = await input;
  } catch (reason) {
    if (typeof rejected === "function") return rejected(reason);
    throw reason;
  }
  if (typeof fulfilled === "function") return fulfilled(value);
  return value;
}

export function promiseCatch(this: any, rejected) {
  return this.then(undefined, rejected);
}

export function promiseFinally(this: any, cleanup) {
  if (typeof cleanup !== "function") return this.then(cleanup, cleanup);
  return this.then(
    async value => { await cleanup(); return value; },
    async reason => { await cleanup(); throw reason; },
  );
}

export function assimilateThenable(value: any, target: any = undefined): Promise<unknown> {
  const native = json_promise_origin(value);
  if (target === undefined && native !== undefined) return readPromise(native, value);
  return new Promise<unknown>((fulfill, reject) => {
    follow(value, target, fulfill, reject);
  });
}

export async function readPromise(native: Promise<void>, value: any): Promise<unknown> {
  await native;
  return json_promise_value(value);
}

function follow(value: any, target: any, fulfill, reject) {
  try {
    if (isObject(value)) {
      if (value === target) throw new TypeError("Promise cannot resolve to itself");
      const native = json_promise_origin(value);
      if (native !== undefined) {
        observePromise(native, value, target, fulfill, reject);
        return;
      }
      const then = value.then;
      if (typeof then === "function") {
        callThen(then, value, target, fulfill, reject);
        return;
      }
    }
    fulfill(value);
  } catch (error) { reject(error); }
}

async function observePromise(native: Promise<void>, value: any, target: any, fulfill, reject) {
  try {
    await 0;
    await native;
    const next = json_promise_value(value);
    follow(next, target, fulfill, reject);
  } catch (error) { reject(error); }
}

async function callThen(then: any, value: any, target: any, fulfill, reject) {
  await 0;
  let called = false;
  try {
    Reflect.apply(then, value, [
      (next: unknown) => {
        if (called) return;
        called = true;
        follow(next, target, fulfill, reject);
      },
      (error: unknown) => {
        if (called) return;
        called = true;
        reject(error);
      },
    ]);
  } catch (error) {
    if (!called) {
      called = true;
      reject(error);
    }
  }
}

export function toPrimitive(value, hint: string): any {
  return primitive(value, hint);
}


export function looseEqual(left: unknown, right: unknown): boolean {
  if (left == null || right == null) return left == null && right == null;
  const a = isObject(left);
  const b = isObject(right);
  if (a && b) return left === right;
  const x = a ? primitive(left, "default") : left;
  const y = b ? primitive(right, "default") : right;
  if (typeof x === typeof y) return x === y;
  return x != null && y != null && typeof x !== "symbol" && typeof y !== "symbol" && json_order(x, y) === 0;
}

/** ToPrimitive, while the arrays of `joining` are being joined. */
function primitive(value: unknown, hint: unknown, joining?: unknown[]): any {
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
    const method: any = (i === 0) === string ? value.toString : value.valueOf;
    if (typeof method === "function") {
      const result: any =
        method === Array.prototype.toString
          ? arrayString(value, joining ?? [])
          : Reflect.apply(method, value, []);
      if (!isObject(result)) {
        return result;
      }
    }
  }
  throw new TypeError("Cannot convert object to primitive value");
}

/** ToString of `value`, while the arrays of `joining` are being joined. */
function text<T>(value: T, joining: unknown[]): string {
  return "" + (typeof value === "object" || typeof value === "function"
    ? primitive(value, "string", joining)
    : value);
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
export function join(array, separator): string {
  return joined(array, separator, []);
}

/** Array.prototype.join. An array that `joining` holds, a cycle, joins to the empty string. */
function joined(array: unknown, separator: unknown, joining: unknown[]): string {
  if (joining.indexOf(array) >= 0) {
    return "";
  }
  const length = lengthOf(array);
  const between = separator === undefined ? "," : text(separator, joining);
  return joinElements(array, length, between, joining);
}

function joinElements<A>(array: A, length: number, between: string, joining: unknown[]): string {
  let result = "";
  for (let i = 0; i < length; i++) {
    if (i > 0) { result += between; }
    if (matchingArrayLayouts(array) && !(i in array)) { continue; }
    const element = array[i];
    if (element === undefined || element === null) { continue; }
    if (typeof element === "object" || typeof element === "function") {
      joining.push(array);
      result += text(element, joining);
      joining.pop();
    } else {
      result += "" + element;
    }
  }
  return result;
}

/** ToNumber of `value`, which rejects a BigInt. */
function toNumber<T>(value: T): number {
  return +(typeof value === "object" || typeof value === "function"
    ? primitive(value, "number")
    : value);
}

/** LengthOfArrayLike of `value`: its `length` as an integer, 0 if not positive. */
function lengthOf<T>(value: T): number {
  const length = Math.trunc(toNumber(value.length));
  return length > 0 ? Math.min(length, 9007199254740991) : 0;
}

function checkArrayLengthLimit(length: number): void {
  if (length >= 4294967296) { throw new RangeError("Invalid array length"); }
}

function requireIterator(iterator: any) {
  if (!isObject(iterator)) throw new TypeError("Result of the Symbol.iterator method is not an object");
  return iterator;
}

export function getIterator<S>(source: S) {
  return requireIterator(source[Symbol.iterator]());
}

// Perry's step ABI uses 2 for an iterator result forwarded intact by yield*.
export function delegateKind() { return 2; }

export function delegateStep(iterator: any, method: any, value: any) {
  return iteratorResult(Reflect.apply(method, iterator, [value]));
}

export function delegateReturn(iterator: any, value: any) {
  const close = iterator.return;
  if (close === undefined || close === null) return undefined;
  return delegateStep(iterator, close, value);
}

export function delegateThrow(iterator: any, value: any) {
  const fail = iterator.throw;
  if (fail !== undefined && fail !== null) return delegateStep(iterator, fail, value);
  closeSync(iterator);
  throw new TypeError("Missing iterator method");
}

type IteratorState = {
  source: any;
  next: any;
  current: any;
  limit: number | undefined;
  sync: boolean;
};

function iteratorState(source: any, next: any, limit: number | undefined): IteratorState {
  const state: IteratorState = { source, next, current: undefined, limit, sync: false };
  return state;
}

/** Open an iterator by calling `method` on `source` and snapshotting its `next`. */
function openWithMethod(source: unknown, method: unknown): IteratorState {
  const iterator = requireIterator(Reflect.apply(method, source, []));
  return iteratorState(iterator, iterator.next, undefined);
}

/**
 * Open a dynamic iterable (or array-like when `arrayLike` is true). Reads `Symbol.iterator` once;
 * a present method opens the iterator protocol, while a nullish method snapshots `length` in
 * array-like mode or throws `TypeError`.
 */
export function openIterator(source: unknown, arrayLike: boolean): IteratorState {
  const method: any = source[Symbol.iterator];
  if (method !== undefined && method !== null) {
    return openWithMethod(source, method);
  }
  if (arrayLike) {
    return arrayLikeState(source);
  }
  throw new TypeError("value is not iterable");
}

export function openAsyncIterator<S>(source: S) {
  if (source === null || source === undefined) throw new TypeError("value is not iterable");
  if (representedAs<ReadableStream<Uint8Array>>(source) || representedAs<ReadableStream>(source)) {
    return readable_get_reader(source);
  }
  return protocolIterator(source);
}

export function nextAsyncIterator<S>(state: S) {
  if (representedAs<ReadableStreamDefaultReader>(state)) return reader_read(state);
  return protocolStep(state, 0, undefined, false);
}

async function fromSyncResult(state: IteratorState, result: any, closeOnRejection: boolean) {
  const step = iteratorResult(result);
  const done = !!step.done;
  const value = step.value;
  try {
    return { done, value: await value };
  } catch (error) {
    if (!done && closeOnRejection) closeIterator(state, true);
    throw error;
  }
}

function iteratorResult(step: any) {
  if (!isObject(step)) throw new TypeError("Iterator result " + text(step, []) + " is not an object");
  return step;
}

export function releaseAsyncIterator<S>(state: S) {
  if (representedAs<ReadableStreamDefaultReader>(state)) reader_release_lock(state);
}

export function closeAsyncIterator<S>(state: S, abrupt: boolean) {
  if (representedAs<ReadableStreamDefaultReader>(state)) return reader_cancel(state);
  return closeProtocolIterator(state, abrupt);
}

async function closeProtocolIterator(state: IteratorState, abrupt: boolean) {
  try {
    await protocolStep(state, 1, undefined, false);
  } catch (error) {
    if (!abrupt) throw error;
  }
}

/** GetIterator with the async hint. Snapshot next, but look up return and throw on demand. */
export function protocolIterator(source: any) {
  const method = source[Symbol.asyncIterator];
  const sync = method === undefined || method === null;
  const state = sync ? openIterator(source, false) : openWithMethod(source, method);
  state.sync = sync;
  return state;
}

/** A loop calls next and return with no arguments. Delegation forwards even undefined. */
async function protocolStep(state: IteratorState, op: number, value: any, supplied: boolean) {
  const method = op === 0 ? state.next : op === 1 ? state.source.return : state.source.throw;
  if (method === undefined || method === null) {
    if (op === 1) return { done: true, value };
    if (op === 2) {
      if (state.sync) closeIterator(state, false);
      else await closeProtocolIterator(state, false);
    }
    throw new TypeError("Missing iterator method");
  }
  const result = supplied ? Reflect.apply(method, state.source, [value]) : Reflect.apply(method, state.source, []);
  if (state.sync) return await fromSyncResult(state, result, op !== 1);
  return iteratorResult(await result);
}

export function generatorSuspension(kind: string, value: any): any {
  return { kind, value };
}

/** The fixed-state frame accepts next (0), return (1) and throw (2). Only that
 * frame decides which catch or finally runs when a suspension completes. */
export function asyncGenerator(step: any): any {
  let tail: any;
  let delegate: any;
  // A queued request resumes in the same job that settles its predecessor.
  async function drain(entry: any) {
    for (;;) {
      let { op, value, resolve, reject } = entry;
      try {
        if (op === 1) {
          try { value = await value; }
          catch (error) { op = 2; value = error; }
        }
        for (;;) {
          if (delegate !== undefined) {
            try {
              const result = await protocolStep(delegate, op, value, true);
              if (!result.done) { resolve({ value: result.value, done: false }); break; }
              value = result.value;
              if (op === 2) op = 0;
            } catch (error) { op = 2; value = error; }
            delegate = undefined;
          }
          const result = step(op, value);
          // Explicit returns were awaited before entering the frame. An async
          // delegate's return result carries its value unchanged through finally.
          if (result.done) { resolve({ value: result.value, done: true }); break; }
          const action = result.value;
          try {
            op = 0;
            if (action.kind === "delegate") {
              delegate = protocolIterator(action.value);
              value = undefined;
            } else {
              value = await action.value;
              if (action.kind === "yield") { resolve({ value, done: false }); break; }
              if (action.kind === "return") op = 1;
            }
          } catch (error) { op = 2; value = error; }
        }
      } catch (error) { reject(error); }
      entry = entry.next;
      if (entry === undefined) { tail = undefined; return; }
    }
  }
  return (op: number, value: any) => new Promise<any>((resolve, reject) => {
    const entry: any = { op, value, resolve, reject, next: undefined };
    const previous = tail;
    tail = entry;
    if (previous === undefined) drain(entry);
    else previous.next = entry;
  });
}

/** The iterator state of the array-like `source`, which reads its length. */
function arrayLikeState(source: unknown): IteratorState {
  return iteratorState(source, undefined, lengthOf(source));
}

/** Save the step without touching its value getter. Infinity signals exhaustion. */
export function stepIterator(state: IteratorState, position: number): number {
  if (state.limit === undefined) {
    const step = iteratorResult(Reflect.apply(state.next, state.source, []));
    if (step.done) {
      return Infinity;
    }
    state.current = step;
    return +position;
  }
  if (position >= state.limit) {
    return Infinity;
  }
  state.current = state.source[position];
  return position;
}

/** Read the current element from a dynamic iterator state (honoring step.value getters lazily). */
export function iteratorValue(state: IteratorState): unknown {
  return state.limit === undefined ? state.current.value : state.current;
}

function closeSync(iterator: any) {
  const close = iterator.return;
  if (close !== undefined && close !== null) iteratorResult(Reflect.apply(close, iterator, []));
}

export function closeIterator(state: IteratorState, abrupt: boolean): number {
  if (state.limit === undefined) {
    if (abrupt) {
      try { closeSync(state.source); } catch {}
    } else closeSync(state.source);
  }
  return 0;
}

/** Iterates once, over an object whose getters are the next elements of `source` in an array pattern. */
export function patternElements(source: unknown): any {
  const state = openIterator(source, false);
  let started = false;
  let done = false;
  const step = (): unknown => {
    if (done) return undefined;
    done = true;
    if (stepIterator(state, 0) === Infinity) return undefined;
    const value = iteratorValue(state);
    done = false;
    return value;
  };
  const elements: any = {
    get next(): unknown { return step(); },
    get rest(): unknown {
      const items: unknown[] = [];
      for (let value = step(); !done; value = step()) items.push(value);
      return items;
    },
  };
  const close = (): any => {
    if (!done) closeIterator(state, false);
    return { value: undefined, done: true };
  };
  const once: any = {
    next(): any {
      if (started) return close();
      started = true;
      return { value: elements, done: false };
    },
    return: close,
    [Symbol.iterator](): any { return once; },
  };
  return once;
}

/** `value` if it is a `Uint8Array` by its internal brand, whatever its prototype. */
function asUint8Array(value: unknown): Uint8Array | undefined {
  return isUint8Array(value) ? (value as any) : undefined;
}

/** Compute the iterator length from typed-array slots or an array-like receiver's getter. */
export function arrayIterLength(source: unknown): number {
  if (source === undefined || source === null) {
    return -1;
  }
  const length = json_typed_array_checked_length(source);
  return length >= 0 ? length : lengthOf(source);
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


export function ordinaryInstanceOf(value: unknown, constructor: unknown): boolean {
  if (!isObject(constructor)) throw new TypeError("Right-hand side of 'instanceof' is not an object");
  if (typeof constructor !== "function") throw new TypeError("Right-hand side of 'instanceof' is not callable");
  if (!isObject(value)) return false;
  const prototype = json_function_target(constructor).prototype;
  if (!isObject(prototype)) throw new TypeError("Function has non-object prototype in instanceof check");
  return json_has_prototype(value, prototype);
}

function restrictedCallee(): never {
  throw new TypeError("Cannot access 'callee' in strict mode");
}

export function argumentObject(items: unknown[]): unknown {
  const result = json_arguments(items);
  json_define_property(result, Symbol.iterator, { value: Array.prototype.values, writable: true, configurable: true });
  json_define_property(result, "callee", { get: restrictedCallee, set: restrictedCallee });
  return result;
}

export function argumentList(target: unknown, list: unknown): unknown[] {
  if (typeof target !== "function") {
    throw new TypeError("callee is not a function");
  }
  return createListFromArrayLike(list);
}

export function constructArguments(target: unknown, list: unknown, newTarget: unknown): unknown[] {
  if (!json_is_constructor(target) || !json_is_constructor(newTarget)) {
    throw new TypeError("value is not a constructor");
  }
  return createListFromArrayLike(list);
}

function createListFromArrayLike(list: unknown): unknown[] {
  if (!isObject(list)) {
    throw new TypeError("CreateListFromArrayLike called on non-object");
  }
  const count = lengthOf(list);
  checkArrayLengthLimit(count);
  const result: unknown[] = [];
  for (let i = 0; i < count; i++) {
    result.push(list[i]);
  }
  return result;
}

export function hasProperty(target: unknown, key: unknown, inherited: boolean): boolean {
  const valid = inherited ? isObject(target) : target !== null && target !== undefined;
  return json_has_property(target, valid ? propertyKey(key) : key, inherited);
}

/** ToPropertyKey of `key`. */
export function propertyKey(key: unknown): any {
  const value: any = primitive(key, "string");
  return typeof value === "symbol" ? value : "" + value;
}


/** The native lookup returns either a value or the getter and setter for guest dispatch. */
export function ordinaryGet(target: unknown, name: unknown, receiver: unknown): any {
  const data = json_own_data(target, name);
  if (data !== undefined) return data;
  const slot = json_property_read(target, name, true);
  const getter = json_accessor(slot, false);
  return getter === undefined ? slot : Reflect.apply(getter, receiver, []);
}

export function installObjectAccessors(holder: any): void {
  Object.defineProperty(holder, "__proto__", {
    get: function(this: any) { return Object.getPrototypeOf(this); },
    set: function(this: any, next: any) {
      if (this === null || this === undefined) throw new TypeError("Invalid prototype receiver");
      if (isObject(this) && (next === null || isObject(next))) Object.setPrototypeOf(this, next);
    },
    configurable: true
  });
}

export function assignProperty(target: unknown, name: unknown, value: unknown): any {
  const slot = json_property_write(target, name, value, true);
  const setter = json_accessor(slot, true);
  if (setter !== undefined) Reflect.apply(setter, target, [value]);
  return value;
}

export function assignIndexedProperty(target: unknown, name: unknown, value: unknown): any {
  if (isObject(value) && json_is_element_key(target, name)) {
    json_property_write(target, name, primitive(value, "number"), false);
    return value;
  }
  if (Array.isArray(target) && name === "length" && isObject(value)) {
    const own: any = Object.getOwnPropertyDescriptor(target, "length");
    if (own !== undefined && own.writable) {
      // Coercion can freeze length. Finish the original Set with its value-only descriptor.
      Object.defineProperty(target, name, { value: arrayLength(value) });
      return value;
    }
  }
  return assignProperty(target, name, value);
}

export function ordinarySet(target: unknown, key: unknown, value: unknown, self: any): boolean {
  if (target === null) throw new TypeError("Cannot set properties of null");
  const name: any = propertyKey(key);
  let holder: any = target;
  let own: any = undefined;
  while (holder !== null) {
    const indexed = json_is_element_key(holder, name);
    if (indexed && holder === self) {
      holder[name] = primitive(value, "number");
      return true;
    }
    own = Object.getOwnPropertyDescriptor(holder, name);
    if (own !== undefined) break;
    if (indexed) return true;
    holder = Object.getPrototypeOf(holder);
  }
  if (own !== undefined && !("value" in own)) {
    const setter: any = own.set;
    if (setter === undefined) {
      return false;
    }
    Reflect.apply(setter, self, [value]);
    return true;
  }
  if ((own !== undefined && !own.writable) || !isObject(self)) {
    return false;
  }
  const existing: any = Object.getOwnPropertyDescriptor(self, name);
  if (existing === undefined) {
    return defineOwn(self, name, { value, writable: true, enumerable: true, configurable: true }, true);
  }
  if (!("value" in existing) || !existing.writable) {
    return false;
  }
  return defineOwn(self, name, { value }, true);
}

export function setSuper(target: unknown, key: unknown, value: unknown, receiver: unknown): any {
  if (!ordinarySet(target, key, value, receiver)) throw new TypeError("Cannot set property");
  return value;
}

/**
 * The fields of `attributes` that ToPropertyDescriptor reads, in its order, as a plain object.
 * A getter or setter that is not a function ends the reading, as Node's check does there; the
 * native definition then raises the same error. So does a mix of accessor and data fields, for
 * which the native definition reads `attributes` itself, since its error names the object.
 */
export function descriptor(attributes: unknown): any {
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
  if (("get" in fields || "set" in fields) && ("value" in fields || "writable" in fields)) {
    return attributes;
  }
  return fields;
}

/** ArraySetLength steps 3–5: ToUint32(value) then ToNumber(value), throwing RangeError on mismatch. */
function arrayLength(value: unknown): number {
  const next = toNumber(value) >>> 0;
  const number = toNumber(value);
  if (next !== number) {
    throw new RangeError("Invalid array length");
  }
  return next;
}

/** An array length converts before validation. A typed element converts only after
 * its attributes and index have been accepted, even if conversion detaches the view. */
function defineOwn(target: any, name: any, fields: any, reflect: boolean): boolean {
  let element: any = undefined;
  if (isObject(fields) && "value" in fields && !("get" in fields) && !("set" in fields)) {
    if (name === "length" && Array.isArray(target)) {
      fields.value = arrayLength(fields.value);
    } else if (json_is_element_key(target, name) && isObject(fields.value)) {
      element = fields.value;
      delete fields.value;
    }
  }
  if (reflect) {
    if (!Reflect.defineProperty(target, name, fields)) return false;
  } else {
    Object.defineProperty(target, name, fields);
  }
  if (element !== undefined) target[name] = primitive(element, "number");
  return true;
}

/** Object.defineProperty. */
export function defineProperty(target, key, attributes): any {
  if (!isObject(target)) {
    return Object.defineProperty(target, key, attributes);
  }
  const name: any = propertyKey(key);
  defineOwn(target, name, descriptor(attributes), false);
  return target;
}

/**
 * Object.defineProperties. Each own property of `properties` that is enumerable when it is
 * reached is read and checked, on a new dynamic object, before the first definition.
 */
export function defineProperties(target, properties): any {
  if (!isObject(target) || !isObject(properties)) {
    return Object.defineProperties(target, properties);
  }
  const keys: any = Reflect.ownKeys(properties);
  const pairs: unknown[] = [];
  for (let i = 0; i < keys.length; i++) {
    const key: any = keys[i];
    if (json_enumerable_property(properties, key)) {
      const read: any = descriptor(properties[key]);
      Object.defineProperty({}, key, read);
      pairs.push(key, read);
    }
  }
  for (let i = 0; i < pairs.length; i += 2) {
    const key: any = pairs[i];
    defineOwn(target, key, pairs[i + 1], false);
  }
  return target;
}

/**
 * The getters and setters that `node --frozen-intrinsics` puts in place of the configurable data
 * properties of the built-in prototypes, which `members` lists as prototype, key and value: a
 * list of prototype, key, getter and setter. Called on another object, a setter assigns its own
 * property or defines one, so an assignment of an inherited built-in member succeeds.
 */
export function overrides(members: unknown[]): unknown[] {
  const result: unknown[] = [];
  for (let i = 0; i + 2 < members.length; i += 3) {
    override(members[i], members[i + 1], members[i + 2], result);
  }
  return result;
}

/** Appends the getter and setter that replace the property `key` of `holder`, `value`. */
function override(holder: any, key: any, value: unknown, result: unknown[]): void {
  const getter: any = function getter() {
    return value;
  };
  const setter: any = function setter(this: any, next: unknown) {
    if (this === holder || Object.hasOwn(this, key)) {
      this[key] = next;
    } else {
      Object.defineProperty(this, key, {
        value: next,
        writable: true,
        enumerable: true,
        configurable: true,
      });
    }
  };
  result.push(holder, key, getter, setter);
}

/** Error.prototype.toString, whose reads of `name` and `message` call getters. */
export function errorToString(error): string {
  if (!isObject(error)) {
    throw new TypeError("Error.prototype.toString requires that 'this' be an Object");
  }
  const name: any = error.name;
  const head = name === undefined ? "Error" : text(name, []);
  const message: any = error.message;
  const tail = message === undefined ? "" : text(message, []);
  if (head === "") {
    return tail;
  }
  return tail === "" ? head : head + ": " + tail;
}

/**
 * The getter and setter of an error's own `stack` accessor, which every error shares. As in V8
 * they are anonymous methods; on an object that is not an error the getter returns undefined
 * and the setter does nothing.
 */
export function stackAccessors(): unknown[] {
  const getter: any = {
    ""(this: any): unknown {
      return this instanceof Error ? this.stack : undefined;
    },
  };
  const setter: any = {
    ""(this: any, value: unknown): void {
      if (this instanceof Error) {
        this.stack = value;
      }
    },
  };
  const result: unknown[] = [];
  result.push(getter[""], setter[""]);
  return result;
}

/** Object.create. */
export function create(prototype, properties): any {
  const object: any = Object.create(prototype);
  return properties === undefined ? object : defineProperties(object, properties);
}


/** Snapshot keys, then check each property after the preceding getter and setter have run. */
export function copyProperties(target: unknown, source: unknown, excluded: any): void {
  const keys = json_copy_keys(source);
  for (let i = 0; i < keys.length; i++) {
    const key: any = keys[i];
    if (excluded !== undefined) {
      let j = 0;
      while (j < excluded.length && key !== excluded[j]) j++;
      if (j < excluded.length) continue;
    }
    if (!json_enumerable_property(source, key)) continue;
    const value = source[key];
    if (excluded === undefined) target[key] = value;
    else json_set(target, key, value);
  }
}

export function cloneData(source: any): any {
  const copies: Map<unknown, unknown> = new Map();
  return cloneValue(source, copies);
}

function cloneError(): never {
  const error: any = new Error("The value could not be cloned");
  error.name = "DataCloneError";
  throw error;
}

export function cloneWithOptions(source: any, options: any): any {
  const transfer = options?.transfer;
  if (transfer === undefined) return cloneData(source);
  const buffers = new Set<ArrayBuffer>();
  for (const buffer of transfer) {
    if (!json_has_brand(buffer, "ArrayBuffer") || buffer_detached(buffer) || buffers.has(buffer)) cloneError();
    buffers.add(buffer);
  }
  const copy = cloneData(source);
  for (const buffer of buffers) buffer_transfer(buffer, buffer_length(buffer));
  return copy;
}

declare function bufferViews(): boolean;

function cloneValue(source: any, copies: Map<unknown, unknown>): any {
  if (typeof source === "function" || typeof source === "symbol") cloneError();
  if (source === null || typeof source !== "object") return source;
  const cached = copies.get(source);
  if (cached !== undefined) return cached;
  if (bufferViews()) {
    if (json_has_brand(source, "ArrayBuffer")) {
      if (buffer_detached(source)) cloneError();
      const buffer = bytes_buffer(bytes_copy(bytes_from_buffer(source)));
      copies.set(source, buffer);
      return buffer;
    }
    if (json_has_brand(source, "DataView")) {
      const buffer = cloneValue(data_view_buffer(source), copies);
      const view = data_view_new(buffer, data_view_offset(source), data_view_length(source));
      copies.set(source, view);
      return view;
    }
    const bytes = json_typed_array_bytes(source);
    if (bytes !== undefined) {
      const buffer = cloneValue(bytes_buffer(bytes), copies);
      const view = json_typed_array_on(source, buffer);
      copies.set(source, view);
      return view;
    }
  }
  if (json_is_error(source)) {
    const name = source.name;
    const message = json_has_own_data(source, "message") ? text(source.message, []) : undefined;
    const target = json_new_error(message, undefined, name);
    if (json_stack_pending(source)) source.stack = errorToString(source);
    const stack = source.stack;
    target.stack = typeof stack === "string" ? stack : undefined;
    copies.set(source, target);
    if (json_has_own_data(source, "cause")) {
      const value = cloneValue(source.cause, copies);
      Object.defineProperty(target, "cause", { value, writable: true, configurable: true });
    }
    return target;
  }
  const target: any = source instanceof Date ? new Date(source.getTime())
    : source instanceof RegExp ? regex_clone(source)
    : source instanceof Map ? new Map<any, any>()
    : source instanceof Set ? new Set<any>()
    : Array.isArray(source) ? new Array(source.length) : {};
  copies.set(source, target);
  if (source instanceof Date || source instanceof RegExp) return target;
  if (source instanceof Map) {
    for (const [key, value] of [...source]) target.set(cloneValue(key, copies), cloneValue(value, copies));
    return target;
  }
  if (source instanceof Set) {
    for (const value of [...source]) target.add(cloneValue(value, copies));
    return target;
  }
  const keys = Object.keys(source);
  for (let i = 0; i < keys.length; i++) {
    const key = keys[i];
    if (!json_enumerable_property(source, key)) continue;
    const value = cloneValue(source[key], copies);
    Object.defineProperty(target, key, { value, enumerable: true, writable: true, configurable: true });
  }
  return target;
}

export function evaluatedData(source: any): any {
  const copies: Map<unknown, unknown> = new Map();
  return evaluatedValue(source, copies);
}

function evaluatedValue(source: any, copies: Map<unknown, unknown>): any {
  if (source === null || typeof source !== "object" || json_typed_array_checked_length(source) >= 0) return source;
  if (source instanceof Date || source instanceof Map || source instanceof Set) return source;
  const cached = copies.get(source);
  if (cached !== undefined) return cached;
  const target: any = Array.isArray(source) ? new Array(source.length) : {};
  copies.set(source, target);
  const keys = json_copy_keys(source);
  for (let i = 0; i < keys.length; i++) target[keys[i]] = evaluatedValue(source[keys[i]], copies);
  return target;
}

export function assign(target: unknown, sources: unknown): any {
  const {} = target;
  const receiver = Object(target);
  for (let i = 0; i < sources.length; i++) {
    copyProperties(receiver, sources[i], undefined);
  }
  return receiver;
}

// The guest visits live properties in order. The native serializer quotes keys and primitives.
export function stringify(value: any, replacer: any, space: any): any {
  const holder: unknown = {};
  holder[""] = value;
  const keys: any = typeof replacer === "function" ? undefined : propertyList(replacer);
  let gap = "";
  switch (typeof json_primitive_value(space)) {
    case "number": {
      const width = toNumber(space);
      if (width > 0) gap = " ".repeat(Math.min(10, Math.floor(width)));
      break;
    }
    case "string": gap = text(space, []).slice(0, 10); break;
  }
  return serialized(holder, "", value, replacer, keys, [], gap);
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
    const type = typeof json_primitive_value(item);
    if (type === "string" || type === "number") {
      const key = text(item, []);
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
  gap: string,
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
  if (!isObject(value)) return JSON.stringify(value);
  const wrapped = json_primitive_value(value);
  switch (typeof wrapped) {
    case "number": return JSON.stringify(toNumber(value));
    case "string": return JSON.stringify(text(value, []));
    case "boolean":
    case "bigint": return JSON.stringify(wrapped);
  }
  if (open.indexOf(value) >= 0) {
    throw new TypeError("Converting circular structure to JSON");
  }
  if (open.length === 128) {
    throw new RangeError("Maximum call stack size exceeded");
  }
  open.push(value);
  const parts: string[] = [];
  const array = Array.isArray(value);
  if (array) {
    const length: number = value.length;
    for (let i = 0; i < length; i++) {
      const member = serialized(value, "" + i, value[i], replacer, keys, open, gap);
      parts.push(member === undefined ? "null" : member);
    }
  } else {
    const names: any = keys === undefined ? Object.keys(value) : keys;
    for (let i = 0; i < names.length; i++) {
      const name: any = names[i];
      const member = serialized(value, name, value[name], replacer, keys, open, gap);
      if (member !== undefined) {
        parts.push(JSON.stringify(name) + (gap ? ": " : ":") + member);
      }
    }
  }
  open.pop();
  let body: string;
  if (gap && parts.length) {
    const end = "\n" + gap.repeat(open.length);
    const line = end + gap;
    body = line + parts.join("," + line) + end;
  } else {
    body = parts.join(",");
  }
  return array ? "[" + body + "]" : "{" + body + "}";
}

/** V8's text of `value` in a message: an object's tag, a primitive as `String` gives it. */
function shown(value: unknown): string {
  return isObject(value) ? Reflect.apply(Object.prototype.toString, value, []) : String(value);
}

/**
 * The values of the iterator `state`, each with its index passed through `callback` called on
 * `self`. With `groups`, each value joins the group under the property key `callback` returns;
 * without, the result lists what `callback` returns. A throwing `callback` closes the iterator.
 */
function collect(state: IteratorState, callback: unknown, self: unknown, groups: unknown): unknown[] {
  const result: unknown[] = [];
  for (let k = 0; stepIterator(state, k) !== Infinity; k++) {
    const value = iteratorValue(state);
    if (callback === undefined) {
      result.push(value);
      continue;
    }
    let output: unknown;
    try {
      output = Reflect.apply(callback, self, [value, k]);
      if (groups !== undefined) {
        output = propertyKey(output);
      }
    } catch (error) {
      closeIterator(state, true);
      throw error;
    }
    if (groups === undefined) {
      result.push(output);
    } else if (Object.hasOwn(groups, output)) {
      groups[output].push(value);
    } else {
      groups[output] = [value];
    }
  }
  return result;
}

/** The check of Array.from and %TypedArray%.from on `map` before their source is read. */
function checkFrom<F>(map: F): void {
  if (map !== undefined && typeof map !== "function") {
    throw notFunction(map);
  }
}

/** Node's TypeError for a call of `value`, which is not a function. */
function notFunction<T>(value: T): TypeError {
  const kind = typeof value;
  const display = kind === "string" ? '"' + value + '"' : text(value, []);
  return new TypeError(kind + (isObject(value) || kind === "symbol" ? "" : " " + display) + " is not a function");
}

/**
 * `result`, which a constructor made, with each value of the iterator `state` passed through
 * `map` on `self` and defined at its index before the next is read, then `length` set, as
 * Array.from and Array.of do. A failing `map` or definition closes the iterator.
 */
function defined(result: any, state: IteratorState, map: unknown, self: unknown): unknown {
  let k = 0;
  for (; stepIterator(state, k) !== Infinity; k++) {
    const value = iteratorValue(state);
    try {
      const output = map === undefined ? value : Reflect.apply(map, self, [value, k]);
      Object.defineProperty(result, k, { value: output, writable: true, enumerable: true, configurable: true });
    } catch (error) {
      closeIterator(state, true);
      throw error;
    }
  }
  result.length = k;
  return result;
}

/** Array.from with the ordinary Array constructor. Native iterables keep their element type. */
export function arrayFromItems(items, map, self) {
  checkFrom(map);
  if (nativeArrayIterator(items) || typeof items === "string" ||
      instanceOf(items, "Set") || instanceOf(items, "Map") || instanceOf(items, "NativeCursor")) {
    if (typeof map === "undefined") { return [...items]; }
    const result = [];
    for (const value of items) {
      result.push(Reflect.apply(map, self, [value, result.length]));
    }
    return result;
  }
  return collect(openIterator(items, true), map, self, undefined);
}

/**
 * Array.from of `items` on `receiver`, which `constructor` tells is a constructor. Another
 * constructor than Array makes the result before the values are read: with no argument for an
 * iterable, with the length for an array-like.
 */
export function arrayFrom(receiver: unknown, constructor: unknown, items: unknown, map: unknown, self: unknown): unknown {
  if (!constructor || receiver === Array) {
    return arrayFromItems(items, map, self);
  }
  checkFrom(map);
  const method: any = items[Symbol.iterator];
  if (method === undefined || method === null) {
    const state = arrayLikeState(items);
    return defined(new receiver(state.limit), state, map, self);
  }
  const result: any = new receiver();
  return defined(result, openWithMethod(items, method), map, self);
}

/** Array.of on `receiver`, which `constructor` tells is a constructor, its arguments in `items`. */
export function arrayOf(receiver: unknown, constructor: unknown, items: unknown): unknown {
  if (!constructor || receiver === Array) {
    return items;
  }
  return defined(new receiver(items.length), arrayLikeState(items), undefined, undefined);
}

/** The check of %TypedArray%.from and %TypedArray%.of that `receiver` is a constructor. */
function bytesReceiver(receiver: unknown, constructor: unknown): void {
  if (!constructor) {
    throw new TypeError((isObject(receiver) ? "#<Object>" : text(receiver, [])) + " is not a constructor");
  }
}

/**
 * The byte view of at least `length` elements that the constructor `receiver` of `name` makes,
 * checked by its internal length, which no own `length` property changes.
 */
function madeBytes(receiver: any, name: string, length: number): any {
  const result: any = new receiver(length);
  const count = json_typed_array_length(result);
  if (count < 0) {
    throw new TypeError("Method " + name + " called on incompatible receiver " + shown(result));
  }
  if (count < length) {
    throw new TypeError("Derived TypedArray constructor created an array which was too small");
  }
  return result;
}

/**
 * The values of `source` as %TypedArray%.from reads them: an iterable's, all read before the
 * view is made, or `source` itself, an array-like whose elements are read as they are written.
 */
function sourceValues(source: unknown): any {
  const method: any = source[Symbol.iterator];
  if (method === undefined || method === null) {
    return source;
  }
  return collect(openWithMethod(source, method), undefined, undefined, undefined);
}

/** `result` with `length` values of `values` written in turn, each passed through `map` on `self`. */
function written<R, V, F, S>(result: R, values: V, length: number, map: F, self: S, offset: number = 0): R {
  for (let k = 0; k < length; k++) {
    const value = map === undefined ? values[k] : Reflect.apply(map, self, [values[k], k]);
    result[offset + k] = typeof value === "object" || typeof value === "function"
      ? primitive(value, "number")
      : value;
  }
  return result;
}

/**
 * %TypedArray%.from of `source` on `receiver`, which `constructor` tells is a constructor, each
 * value passed through `map` on `self`.
 */
export function typedArrayFrom(receiver: unknown, constructor: unknown, source: unknown, map: unknown, self: unknown): unknown {
  bytesReceiver(receiver, constructor);
  return typedFrom(source, map, self, size => madeBytes(receiver, "%TypedArray%.from", size));
}

/** %TypedArray%.of on `receiver`, which `constructor` tells is a constructor, its arguments in `items`. */
export function typedArrayOf(receiver: unknown, constructor: unknown, items: unknown): unknown {
  bytesReceiver(receiver, constructor);
  const result = madeBytes(receiver, "%TypedArray%.of", items.length);
  return written(result, items, items.length, undefined, undefined);
}

/**
 * The prototype that a class whose `extends` clause gives `parent` inherits, with `constructor`
 * telling whether `parent` is one: ClassDefinitionEvaluation's checks of the parent.
 */
export function heritage(parent: unknown, constructor: boolean): unknown {
  if (parent === null) {
    return null;
  }
  if (!constructor) {
    throw new TypeError("Class extends value " + shown(parent) + " is not a constructor or null");
  }
  const prototype: unknown = parent.prototype;
  if (prototype !== null && !isObject(prototype)) {
    throw new TypeError("Class extends value does not have valid prototype property " + shown(prototype));
  }
  return prototype;
}

/** Object.fromEntries: each entry of the iterable `entries` defines an own data property. */
export function fromEntries(entries: unknown): any {
  if (entries === undefined || entries === null) {
    throw new TypeError("undefined is not iterable");
  }
  const result: unknown = {};
  for (const entry of entries) {
    if (!isObject(entry)) {
      throw new TypeError("Iterator value " + text(entry, []) + " is not an entry object");
    }
    const key = entry[0];
    const value = entry[1];
    Object.defineProperty(result, propertyKey(key), {
      value,
      writable: true,
      enumerable: true,
      configurable: true,
    });
  }
  return result;
}

/** Object.groupBy: the values of the iterable `items` by the key `callback` gives each. */
export function groupBy(items: unknown, callback: unknown): any {
  if (items === undefined || items === null) {
    throw new TypeError("Object.groupBy called on null or undefined");
  }
  if (typeof callback !== "function") {
    throw new TypeError(text(callback, []) + " is not a function");
  }
  const groups: any = Object.create(null);
  collect(openIterator(items, false), callback, undefined, groups);
  return groups;
}

/**
 * Error.captureStackTrace of `target`: an own `stack` accessor whose first read formats the
 * target as Error.prototype.toString does, the whole stack Perry records, and whose write
 * replaces it.
 */
export function captureStackTrace(target: unknown): unknown {
  if (!isObject(target)) {
    throw new TypeError("invalid_argument");
  }
  let stack: unknown;
  let formatted = false;
  const accessors: any = {
    get(): unknown {
      if (!formatted) {
        stack = errorToString(target);
        formatted = true;
      }
      return stack;
    },
    set(value: unknown): void {
      stack = value;
      formatted = true;
    },
  };
  Object.defineProperty(target, "stack", {
    get: accessors.get,
    set: accessors.set,
    enumerable: false,
    configurable: true,
  });
  return undefined;
}
