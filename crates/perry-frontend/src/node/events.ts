// `node:events` as Node implements it: `EventEmitter`, also the default export, and its
// functions on emitters and `EventTarget`s.
//
// Differences from Node:
// - Event names are strings. `errorMonitor`, `captureRejectionSymbol` and the symbols for
//   `EventTarget` maxima are absent.
// - Listeners are records in the `Map` `_events`, so an emitter with listeners serializes and
//   enumerates differently. A `once` listener is not wrapped, so `rawListeners` is absent.
// - Adding a listener for `newListener` or `removeListener` throws a TypeError that names the
//   event: neither event is emitted.
// - `captureRejections`, `on`, `init`, `usingDomains`, `EventEmitterAsyncResource` and
//   `addAbortListener` are absent.
// - `once` rejects with a TypeError for an `EventTarget`: an `Event` in its `unknown[]` result
//   would lose its accessors. The two listeners it adds to an emitter remove each other from
//   the receiver of their call, so a direct call with another receiver differs from Node.
// - `defaultMaxListeners` is a plain field, so direct assignment is not range-validated.
// - `setMaxListeners` accepts emitters and `EventTarget`s, not other objects with a
//   `setMaxListeners` method.
// - An unhandled `error` event that is not an Error describes objects with `String`, not
//   `util.inspect`. Node prints a warning to stderr for more listeners than the maximum; here
//   none prints.
import {
  coded,
  EventTarget,
  eventTargetState,
  getDefaultMaxListeners,
  invalidArgType,
  Listener as TargetListener,
  setDefaultMaxListeners,
  setTargetMaxListeners,
} from "web:globals";

type Callback = (...args: unknown[]) => unknown;

/** A registered listener. */
class Handler {
  // Set after construction, as for the listeners of an `EventTarget`.
  callback!: Callback;
  once = false;
  /** A `once` listener was called. */
  fired = false;
}

/** A registered listener list with a unique numeric id so reentrant replacements stay distinct. */
class HandlerList {
  id: number;
  items: Handler[] = [];
  constructor(id: number) {
    this.id = id;
  }
}

let nextListId = 1;

/**
 * Typed internal state of an `EventEmitter`. Stored in a module table keyed by numeric id so
 * subclasses (which run as dynamic objects) keep typed `Map` and `Handler[]` storage.
 */
class EmitterState {
  events = new Map<string, HandlerList>();
  eventsCount = 0;
  maxListeners: number | undefined = undefined;
}

let nextEmitterId = 1;
const emitterStates = new Map<number, EmitterState>();

function hasEmitterState(id: number | undefined): boolean {
  return id !== undefined && emitterStates.has(id);
}

function emitterStateById(id: number): EmitterState {
  const state = emitterStates.get(id);
  if (state === undefined) {
    throw new Error("missing emitter state");
  }
  return state;
}

function allocEmitterState(): number {
  const id = nextEmitterId++;
  emitterStates.set(id, new EmitterState());
  return id;
}

function getOrCreateById(id: number): EmitterState {
  if (!emitterStates.has(id)) {
    emitterStates.set(id, new EmitterState());
  }
  return emitterStateById(id);
}

function releaseIfIdle(id: number | undefined, state: EmitterState): void {
  if (state.eventsCount === 0 && state.maxListeners === undefined && id !== undefined) {
    emitterStates.delete(id);
  }
}

/** Node's `addNumericalSeparator`. */
function separated(text: string): string {
  let result = "";
  let end = text.length;
  const start = text.startsWith("-") ? 1 : 0;
  for (; end >= start + 4; end -= 3) {
    result = `_${text.slice(end - 3, end)}${result}`;
  }
  return `${text.slice(0, end)}${result}`;
}

/** `value` as a count of listeners, the `name` argument. */
function count(value, name: string): number {
  if (typeof value !== "number") {
    throw invalidArgType(name, "of type number", value);
  }
  if (!(value >= 0)) {
    const text = Number.isInteger(value) && Math.abs(value) > 4294967296 ? separated(`${value}`) : `${value}`;
    throw coded(
      new RangeError(`The value of "${name}" is out of range. It must be >= 0. Received ${text}`),
      "ERR_OUT_OF_RANGE",
    );
  }
  return value;
}

/** `text` quoted and escaped as `util.inspect` shows a string. */
function quoted(text: string): string {
  let quote = "'";
  if (text.includes("'")) {
    if (!text.includes('"')) {
      quote = '"';
    } else if (!text.includes("`") && !text.includes("${")) {
      quote = "`";
    }
  }
  let result = "";
  for (const char of text) {
    const code = char.charCodeAt(0);
    if (char === quote || char === "\\") {
      result += `\\${char}`;
    } else if (code === 8) {
      result += "\\b";
    } else if (code === 9) {
      result += "\\t";
    } else if (code === 10) {
      result += "\\n";
    } else if (code === 12) {
      result += "\\f";
    } else if (code === 13) {
      result += "\\r";
    } else if (code < 0x20 || (code >= 0x7f && code <= 0x9f)) {
      result += `\\x${code.toString(16).toUpperCase().padStart(2, "0")}`;
    } else {
      result += char;
    }
  }
  return `${quote}${result}${quote}`;
}

/** The exception of an `error` event without listeners. */
function unhandled(value): Error {
  if (value instanceof Error) {
    return value;
  }
  let text: string;
  if (typeof value === "string") {
    text = quoted(value);
  } else if (Object.is(value, -0)) {
    text = "-0";
  } else if (typeof value === "bigint") {
    text = `${value}n`;
  } else {
    text = String(value);
  }
  const error = coded(new Error(`Unhandled error. (${text})`), "ERR_UNHANDLED_ERROR");
  (error as Error & { context?: unknown }).context = value;
  return error;
}

function notEmitted(type: string): void {
  if (type === "newListener" || type === "removeListener") {
    throw new TypeError(`The ${type} event of EventEmitter is not supported`);
  }
}

function addToState(state: EmitterState, type: string, listener, prepend: boolean, once: boolean): void {
  if (typeof listener !== "function") {
    throw invalidArgType("listener", "of type function", listener);
  }
  notEmitted(type);
  let list = state.events.get(type);
  if (list === undefined) {
    list = new HandlerList(nextListId++);
    state.events.set(type, list);
    state.eventsCount++;
  }
  const handler = new Handler();
  handler.callback = listener;
  handler.once = once;
  if (prepend) {
    list.items.splice(0, 0, handler);
  } else {
    list.items.push(handler);
  }
}

/** Remove `list.items[index]`, a listener for `type`, without touching a replacement list. */
function remove(
  id: number | undefined,
  state: EmitterState,
  type: string,
  list: HandlerList,
  index: number,
): void {
  list.items.splice(index, 1);
  if (list.items.length === 0) {
    const current = state.events.get(type);
    if (current !== undefined && current.id === list.id) {
      state.events.delete(type);
      state.eventsCount--;
      releaseIfIdle(id, state);
    }
  }
}

/** Whether `name` is an array index, which object keys list first in ascending order. */
function isIndex(name: string): boolean {
  const value = Number(name);
  return Number.isInteger(value) && value >= 0 && value < 4294967295 && `${value}` === name;
}

export class EventEmitter {
  static EventEmitter = EventEmitter;
  static defaultMaxListeners = 10;
  _eeId: number | undefined = undefined;

  constructor(options?: unknown | null) {
    const settings: any =
      options !== null && (typeof options === "object" || typeof options === "function")
        ? options
        : undefined;
    if (settings?.captureRejections) {
      throw new TypeError("The captureRejections option of EventEmitter is not supported");
    }
  }

  setMaxListeners(n) {
    let id = this._eeId;
    if (typeof id !== "number") {
      id = allocEmitterState();
      this._eeId = id;
    }
    const state = getOrCreateById(+id);
    state.maxListeners = count(n, "setMaxListeners");
    return this;
  }

  getMaxListeners(): number {
    const id = this._eeId;
    if (typeof id === "number" && hasEmitterState(+id)) {
      const max = emitterStateById(+id).maxListeners;
      if (max !== undefined) {
        return max;
      }
    }
    return EventEmitter.defaultMaxListeners;
  }

  emit(type: string, ...args: unknown[]): boolean {
    const id = this._eeId;
    if (typeof id !== "number" || !hasEmitterState(+id)) {
      if (type === "error") {
        if (args.length === 0) {
          throw unhandled(undefined);
        }
        throw unhandled(args[0]);
      }
      return false;
    }
    const numId = +id;
    const state = emitterStateById(numId);
    const list = state.events.get(type);
    if (list === undefined) {
      if (type === "error") {
        if (args.length === 0) {
          throw unhandled(undefined);
        }
        throw unhandled(args[0]);
      }
      return false;
    }
    // Listeners added or removed by a listener take effect at the next emit.
    for (const handler of list.items.slice()) {
      if (handler.once) {
        if (handler.fired) {
          continue;
        }
        handler.fired = true;
        const index = list.items.indexOf(handler);
        if (index >= 0) {
          remove(numId, state, type, list, index);
        }
      }
      handler.callback.apply(this, args);
    }
    return true;
  }

  addListener(type: string, listener) {
    let id = this._eeId;
    if (typeof id !== "number") {
      id = allocEmitterState();
      this._eeId = id;
    }
    addToState(getOrCreateById(+id), type, listener, false, false);
    return this;
  }

  on(type: string, listener) {
    let id = this._eeId;
    if (typeof id !== "number") {
      id = allocEmitterState();
      this._eeId = id;
    }
    addToState(getOrCreateById(+id), type, listener, false, false);
    return this;
  }

  prependListener(type: string, listener) {
    let id = this._eeId;
    if (typeof id !== "number") {
      id = allocEmitterState();
      this._eeId = id;
    }
    addToState(getOrCreateById(+id), type, listener, true, false);
    return this;
  }

  once(type: string, listener) {
    let id = this._eeId;
    if (typeof id !== "number") {
      id = allocEmitterState();
      this._eeId = id;
    }
    addToState(getOrCreateById(+id), type, listener, false, true);
    return this;
  }

  prependOnceListener(type: string, listener) {
    let id = this._eeId;
    if (typeof id !== "number") {
      id = allocEmitterState();
      this._eeId = id;
    }
    addToState(getOrCreateById(+id), type, listener, true, true);
    return this;
  }

  removeListener(type: string, listener) {
    if (typeof listener !== "function") {
      throw invalidArgType("listener", "of type function", listener);
    }
    const id = this._eeId;
    if (typeof id === "number" && hasEmitterState(+id)) {
      const numId = +id;
      const state = emitterStateById(numId);
      const list = state.events.get(type);
      if (list !== undefined) {
        for (let index = list.items.length - 1; index >= 0; index--) {
          if (list.items[index].callback === listener) {
            remove(numId, state, type, list, index);
            break;
          }
        }
      }
    }
    return this;
  }

  off(type: string, listener) {
    return this.removeListener(type, listener);
  }

  removeAllListeners(...args: unknown[]) {
    const id = this._eeId;
    if (typeof id === "number" && hasEmitterState(+id)) {
      const numId = +id;
      const state = emitterStateById(numId);
      if (args.length === 0) {
        state.events.clear();
        state.eventsCount = 0;
        releaseIfIdle(numId, state);
      } else {
        const key = `${args[0]}`;
        if (state.events.delete(key)) {
          state.eventsCount--;
          releaseIfIdle(numId, state);
        }
      }
    }
    return this;
  }

  listeners(type: string) {
    const id = this._eeId;
    const list =
      typeof id === "number" && hasEmitterState(+id)
        ? emitterStateById(+id).events.get(type)
        : undefined;
    return (list !== undefined ? list.items : []).map((handler) => handler.callback);
  }

  listenerCount(type: string, listener?): number {
    const id = this._eeId;
    if (typeof id !== "number" || !hasEmitterState(+id)) {
      return 0;
    }
    const list = emitterStateById(+id).events.get(type);
    if (list === undefined) {
      return 0;
    }
    if (listener === undefined || listener === null) {
      return list.items.length;
    }
    let matching = 0;
    for (const handler of list.items) {
      if (handler.callback === listener) {
        matching++;
      }
    }
    return matching;
  }

  eventNames(): string[] {
    const id = this._eeId;
    const indices: string[] = [];
    const names: string[] = [];
    if (typeof id === "number" && hasEmitterState(+id)) {
      for (const name of emitterStateById(+id).events.keys()) {
        if (isIndex(name)) {
          indices.push(name);
        } else {
          names.push(name);
        }
      }
    }
    indices.sort((a, b) => Number(a) - Number(b));
    return indices.concat(names);
  }

  static getEventListeners(emitterOrTarget, type: string) {
    return getEventListeners(emitterOrTarget, type);
  }

  static getMaxListeners(emitterOrTarget): number {
    return getMaxListeners(emitterOrTarget);
  }

  static setMaxListeners(n = EventEmitter.defaultMaxListeners, ...eventTargets): void {
    setMaxListeners(n, ...eventTargets);
  }

  static listenerCount(emitterOrTarget, type: string): number {
    return listenerCount(emitterOrTarget, type);
  }

  static once(
    emitter,
    name: string,
    options?: { signal?: unknown } | null,
  ): Promise<unknown[]> {
    return once(emitter, name, options);
  }
}

/** The listeners for `type` of `target`, in registration order. */
function targetListeners(target: EventTarget, type: string): unknown[] {
  const callbacks: unknown[] = [];
  let item: TargetListener | undefined = eventTargetState(target).events.get(type)?.first;
  while (item !== undefined) {
    callbacks.push(item.callback);
    item = item.next;
  }
  return callbacks;
}

export function getEventListeners(emitterOrTarget, type: string) {
  if (emitterOrTarget instanceof EventEmitter) {
    return emitterOrTarget.listeners(type);
  }
  if (emitterOrTarget instanceof EventTarget) {
    return targetListeners(emitterOrTarget, type);
  }
  throw invalidArgType("emitter", "an instance of EventEmitter or EventTarget", emitterOrTarget);
}

export function getMaxListeners(emitterOrTarget): number {
  if (emitterOrTarget instanceof EventEmitter) {
    return emitterOrTarget.getMaxListeners();
  }
  if (emitterOrTarget instanceof EventTarget) {
    return eventTargetState(emitterOrTarget).maxListeners;
  }
  throw invalidArgType("emitter", "an instance of EventEmitter or EventTarget", emitterOrTarget);
}

function setTargetMax(target, max: number): void {
  if (target instanceof EventTarget) {
    setTargetMaxListeners(target, max);
  } else if (target instanceof EventEmitter) {
    target.setMaxListeners(max);
  } else {
    throw invalidArgType("eventTargets", "an instance of EventEmitter or EventTarget", target);
  }
}

export function setMaxListeners(n = EventEmitter.defaultMaxListeners, ...eventTargets): void {
  const max = count(n, "setMaxListeners");
  if (eventTargets.length === 0) {
    EventEmitter.defaultMaxListeners = max;
    setDefaultMaxListeners(max);
    return;
  }
  for (let index = 0; index < eventTargets.length; index++) {
    setTargetMax(eventTargets[index], max);
  }
}

export function listenerCount(emitterOrTarget, type: string): number {
  if (emitterOrTarget instanceof EventEmitter) {
    return emitterOrTarget.listenerCount(type);
  }
  if (emitterOrTarget instanceof EventTarget) {
    return eventTargetState(emitterOrTarget).events.get(type)?.size ?? 0;
  }
  throw invalidArgType("emitter", "an instance of EventEmitter or EventTarget", emitterOrTarget);
}

/** The arguments of the next `name` event, or the argument of an `error` event before it. */
export function once(
  emitter,
  name: string,
  options?: { signal?: unknown } | null,
): Promise<unknown[]> {
  return new Promise((resolve, reject) => {
    if (options === null) {
      throw invalidArgType("options", "of type object", options);
    }
    // No value here is an `AbortSignal`.
    const signal = options?.signal;
    if (signal !== undefined) {
      throw invalidArgType("options.signal", "an instance of AbortSignal", signal);
    }
    if (emitter instanceof EventEmitter) {
      // Each listener reaches the emitter through `this`, which `emit` sets: an emitter in a
      // closure environment would make the stored listeners a recursive layout.
      const rejecter = function (this: EventEmitter, error: unknown) {
        this.removeListener(name, resolver);
        const reason: unknown = error;
        reject(reason);
      };
      const resolver = function (this: EventEmitter, ...args: unknown[]) {
        this.removeListener("error", rejecter);
        // A copy with `unknown` elements: `args` holds the arguments' own types.
        const values: unknown[] = [...args];
        resolve(values);
      };
      emitter.once(name, resolver);
      if (name !== "error") {
        emitter.once("error", rejecter);
      }
    } else if (emitter instanceof EventTarget) {
      throw new TypeError("events.once is not supported for an EventTarget");
    } else {
      throw invalidArgType("emitter", "an instance of EventEmitter", emitter);
    }
  });
}

export { EventEmitter as default };
