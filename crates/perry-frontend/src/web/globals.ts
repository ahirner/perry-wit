// Web globals as Node implements them: `Event` and `EventTarget`. A free reference to one of these
// names in any module reads this module's export of it. Built-in modules also import the
// internals exported here; source modules cannot import this module.
//
// Differences from Node:
// - A class reads private fields only through `this`, so `Event` and `EventTarget` each have one
//   method that Node lacks, `eventState` and `eventTargetState`. Through them `dispatchEvent` and
//   `node:events` reach the state.
// - Classes in an inheritance chain do not support private fields, so `CustomEvent` is absent and
//   a class that extends `Event` or `EventTarget` does not compile.
// - A listener is a function: listener objects with `handleEvent` are not accepted. The `signal`
//   option throws a TypeError that names it.
// - `timeStamp` is absent: it needs a clock import.
// - An argument error describes an object that is not an array as `an instance of Object`,
//   whatever its class: an object has no `constructor` property.
// - Node prints a warning to stderr for a `null` listener and for more listeners than the maximum;
//   here neither prints.

/** A Node error: `error` with the own property `code`. */
export function coded(error: Error, code: string): Error {
  (error as Error & { code?: string }).code = code;
  return error;
}

/** Node's description of a received value in argument errors. */
export function received(value: unknown): string {
  if (value === null) {
    return "null";
  }
  if (value === undefined) {
    return "undefined";
  }
  if (typeof value === "number") {
    return value === 0 && 1 / value < 0 ? "type number (-0)" : `type number (${value})`;
  }
  if (typeof value === "boolean") {
    return `type boolean (${value})`;
  }
  if (typeof value === "bigint") {
    return `type bigint (${value}n)`;
  }
  if (typeof value === "symbol") {
    return `type symbol (${String(value)})`;
  }
  if (typeof value === "string") {
    const text = value.length > 28 ? `${value.slice(0, 25)}...` : value;
    return text.includes("'") ? `type string (${JSON.stringify(text)})` : `type string ('${text}')`;
  }
  if (typeof value === "function") {
    return `function ${value.name}`;
  }
  return Array.isArray(value) ? "an instance of Array" : "an instance of Object";
}

/** `ERR_INVALID_ARG_TYPE` for the argument, or with a dot the property, `name`. */
export function invalidArgType(name: string, expected: string, value: unknown): Error {
  const kind = name.includes(".") ? "property" : "argument";
  return coded(
    new TypeError(`The "${name}" ${kind} must be ${expected}. Received ${received(value)}`),
    "ERR_INVALID_ARG_TYPE",
  );
}

/** Node ignores a `null` or `undefined` listener and rejects other values that are not functions. */
function rejectListener(listener): void {
  if (listener === null || listener === undefined) {
    return;
  }
  if (typeof listener === "object") {
    throw new TypeError("Event listener objects with handleEvent are not supported");
  }
  throw invalidArgType("listener", "an instance of EventListener", listener);
}

/** The state of an `Event`, which `EventTarget.dispatchEvent` updates. */
export class EventState {
  type: string;
  bubbles: boolean;
  cancelable: boolean;
  composed: boolean;
  defaultPrevented = false;
  propagationStopped = false;
  /** `stopImmediatePropagation` was called: the dispatch skips the remaining listeners. */
  stopped = false;
  dispatching = false;
  inPassiveListener = false;
  target: EventTarget | null = null;
  constructor(type: string, bubbles: boolean, cancelable: boolean, composed: boolean) {
    this.type = type;
    this.bubbles = bubbles;
    this.cancelable = cancelable;
    this.composed = composed;
  }
}

export interface EventInit {
  bubbles?: boolean;
  cancelable?: boolean;
  composed?: boolean;
}

export class Event {
  static readonly NONE = 0;
  static readonly CAPTURING_PHASE = 1;
  static readonly AT_TARGET = 2;
  static readonly BUBBLING_PHASE = 3;
  #state: EventState;

  constructor(type: string, options?: EventInit | null) {
    this.#state = new EventState(
      `${type}`,
      !!options?.bubbles,
      !!options?.cancelable,
      !!options?.composed,
    );
  }

  /** Not in Node: the state `EventTarget.dispatchEvent` updates. */
  eventState(): EventState {
    return this.#state;
  }

  initEvent(type: string, bubbles = false, cancelable = false): void {
    if (this.#state.dispatching) {
      return;
    }
    this.#state.type = `${type}`;
    this.#state.bubbles = !!bubbles;
    this.#state.cancelable = !!cancelable;
  }
  stopImmediatePropagation(): void {
    this.stopPropagation();
    this.#state.stopped = true;
  }
  preventDefault(): void {
    if (this.#state.cancelable && !this.#state.inPassiveListener) {
      this.#state.defaultPrevented = true;
    }
  }
  get target() {
    return this.#state.target;
  }
  get currentTarget() {
    return this.#state.dispatching ? this.#state.target : null;
  }
  get srcElement() {
    return this.#state.target;
  }
  get type(): string {
    return this.#state.type;
  }
  get cancelable(): boolean {
    return this.#state.cancelable;
  }
  get defaultPrevented(): boolean {
    return this.#state.cancelable && this.#state.defaultPrevented;
  }
  composedPath() {
    const target = this.#state.target;
    return this.#state.dispatching && target !== null ? [target] : [];
  }
  get returnValue(): boolean {
    return !this.#state.cancelable || !this.#state.defaultPrevented;
  }
  set returnValue(value: boolean) {
    if (!value) {
      this.preventDefault();
    }
  }
  get bubbles(): boolean {
    return this.#state.bubbles;
  }
  get composed(): boolean {
    return this.#state.composed;
  }
  get eventPhase(): number {
    return this.#state.dispatching ? Event.AT_TARGET : Event.NONE;
  }
  get cancelBubble(): boolean {
    return this.#state.propagationStopped;
  }
  set cancelBubble(value: boolean) {
    if (value) {
      this.#state.propagationStopped = true;
    }
  }
  stopPropagation(): void {
    this.#state.propagationStopped = true;
  }
  get isTrusted(): boolean {
    return false;
  }
}

export type Callback = (event: Event) => void;

/**
 * A registered listener, linked in registration order. A removed listener keeps `next`, so a
 * dispatch that cached it continues with the listener after it.
 */
export class Listener {
  // Set after construction: a constructor parameter of function type would give each listener
  // function its own class instance, which annotations naming `Listener` do not refer to.
  callback!: Callback;
  capture = false;
  once = false;
  passive = false;
  removed = false;
  previous: Listener | undefined = undefined;
  next: Listener | undefined = undefined;
}

/** The listeners of one event type. */
export class Listeners {
  size = 0;
  first: Listener | undefined = undefined;

  /** Unlink `listener`, which stays marked as removed. */
  remove(listener: Listener): void {
    const previous = listener.previous;
    const next = listener.next;
    if (previous === undefined) {
      this.first = next;
    } else {
      previous.next = next;
    }
    if (next !== undefined) {
      next.previous = previous;
    }
    listener.removed = true;
    this.size--;
  }
}

/** The state of an `EventTarget`: its listeners by type and the maximum `node:events` sets. */
export class EventTargetState {
  events = new Map<string, Listeners>();
  /** Unset means `EventEmitter.defaultMaxListeners` when it is read. */
  maxListeners: number | undefined = undefined;
}

export interface EventListenerOptions {
  capture?: boolean;
}

export interface AddEventListenerOptions extends EventListenerOptions {
  once?: boolean;
  passive?: boolean;
  signal?: unknown;
}

export class EventTarget {
  #state = new EventTargetState();

  /** Not in Node: the state `node:events` reads. */
  eventTargetState(): EventTargetState {
    return this.#state;
  }

  addEventListener(
    type: string,
    listener,
    options?: boolean | AddEventListenerOptions | null,
  ): void {
    const settings = typeof options === "object" ? options : undefined;
    if (settings?.signal !== undefined) {
      throw new TypeError("The signal option of addEventListener is not supported");
    }
    if (typeof listener !== "function") {
      rejectListener(listener);
      return;
    }
    const capture = typeof options === "boolean" ? options : !!settings?.capture;
    const name = `${type}`;
    let listeners = this.#state.events.get(name);
    if (listeners === undefined) {
      listeners = new Listeners();
      this.#state.events.set(name, listeners);
    }
    let last: Listener | undefined = undefined;
    for (let item = listeners.first; item !== undefined; item = item.next) {
      if (item.callback === listener && item.capture === capture) {
        return;
      }
      last = item;
    }
    const added = new Listener();
    added.callback = listener;
    added.capture = capture;
    added.once = !!settings?.once;
    added.passive = !!settings?.passive;
    added.previous = last;
    if (last === undefined) {
      listeners.first = added;
    } else {
      last.next = added;
    }
    listeners.size++;
  }

  removeEventListener(
    type: string,
    listener,
    options?: boolean | EventListenerOptions | null,
  ): void {
    if (typeof listener !== "function") {
      rejectListener(listener);
      return;
    }
    const capture = typeof options === "boolean" ? options : options?.capture === true;
    const name = `${type}`;
    const listeners = this.#state.events.get(name);
    if (listeners === undefined) {
      return;
    }
    for (let item = listeners.first; item !== undefined; item = item.next) {
      if (item.callback === listener && item.capture === capture) {
        listeners.remove(item);
        if (listeners.size === 0) {
          this.#state.events.delete(name);
        }
        return;
      }
    }
  }

  /**
   * Call the listeners of `event.type` in registration order. As in Node, the event stops being
   * dispatched after each call that returns, so later listeners see `eventPhase` 0. A listener
   * that throws does not stop the dispatch; its exception is reported as uncaught afterwards.
   */
  dispatchEvent(event: Event): boolean {
    if (!(event instanceof Event)) {
      throw invalidArgType("event", "an instance of Event", event);
    }
    const state = event.eventState();
    if (state.dispatching) {
      throw coded(
        new Error(`The event "${state.type}" is already being dispatched`),
        "ERR_EVENT_RECURSION",
      );
    }
    state.target = this;
    state.dispatching = true;
    const listeners = this.#state.events.get(state.type);
    if (listeners !== undefined) {
      let item: Listener | undefined = listeners.first;
      while (item !== undefined) {
        if (state.stopped && !item.passive) {
          break;
        }
        const next: Listener | undefined = item.next;
        if (!item.removed && !state.stopped) {
          if (item.once) {
            listeners.remove(item);
          }
          state.inPassiveListener = item.passive;
          try {
            item.callback.call(this, event);
            state.dispatching = false;
          } catch (error) {
            // Node rethrows it on the next tick; an unhandled rejection is reported as uncaught.
            void Promise.reject(error);
          }
          state.inPassiveListener = false;
        }
        item = next;
      }
    }
    state.dispatching = false;
    return !event.defaultPrevented;
  }
}
