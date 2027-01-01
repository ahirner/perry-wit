// Web globals as Node implements them: `Event` and `EventTarget`. A free reference to one of these
// names in any module reads this module's export of it. Built-in modules also import the
// internals exported here; source modules cannot import this module.
//
// Differences from Node:
// - `CustomEvent` is absent.
// - A listener is a function: listener objects with `handleEvent` are not accepted. The `signal`
//   option throws a TypeError that names it.
// - `timeStamp` is absent: it needs a clock import.
// - An argument error describes an object that is not an array as `an instance of Object`,
//   whatever its class: an object has no `constructor` property.
// - Node prints a warning to stderr for a `null` listener and for more listeners than the maximum;
//   here neither prints.

export interface PromiseWithResolvers<T> {
  promise: Promise<T>;
  resolve: (value: T | PromiseLike<T>) => void;
  reject: (reason?: unknown) => void;
}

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
  _state: EventState = new EventState("", false, false, false);

  constructor(type: string, options?: unknown | null) {
    if (
      options !== undefined &&
      options !== null &&
      typeof options !== "object" &&
      typeof options !== "function"
    ) {
      throw invalidArgType("options", "of type object", options);
    }
    const settings: any =
      options !== null && (typeof options === "object" || typeof options === "function")
        ? options
        : undefined;
    const state = this._state;
    state.type = `${type}`;
    state.bubbles = settings !== undefined ? !!settings.bubbles : false;
    state.cancelable = settings !== undefined ? !!settings.cancelable : false;
    state.composed = settings !== undefined ? !!settings.composed : false;
  }

  initEvent(type: string, bubbles = false, cancelable = false): void {
    const state = this._state;
    if (state.dispatching) {
      return;
    }
    state.type = `${type}`;
    state.bubbles = !!bubbles;
    state.cancelable = !!cancelable;
  }
  stopImmediatePropagation(): void {
    this.stopPropagation();
    this._state.stopped = true;
  }
  preventDefault(): void {
    const state = this._state;
    if (state.cancelable && !state.inPassiveListener) {
      state.defaultPrevented = true;
    }
  }
  get target() {
    return this._state.target;
  }
  get currentTarget() {
    const state = this._state;
    return state.dispatching ? state.target : null;
  }
  get srcElement() {
    return this._state.target;
  }
  get type(): string {
    return this._state.type;
  }
  get cancelable(): boolean {
    return this._state.cancelable;
  }
  get defaultPrevented(): boolean {
    const state = this._state;
    return state.cancelable && state.defaultPrevented;
  }
  composedPath(): EventTarget[] {
    const state = this._state;
    const target = state.target;
    const path: EventTarget[] = [];
    if (state.dispatching && target !== null) {
      path.push(target);
    }
    return path;
  }
  get returnValue(): boolean {
    const state = this._state;
    return !state.cancelable || !state.defaultPrevented;
  }
  set returnValue(value: boolean) {
    if (!value) {
      this.preventDefault();
    }
  }
  get bubbles(): boolean {
    return this._state.bubbles;
  }
  get composed(): boolean {
    return this._state.composed;
  }
  get eventPhase(): number {
    return this._state.dispatching ? Event.AT_TARGET : Event.NONE;
  }
  get cancelBubble(): boolean {
    return this._state.propagationStopped;
  }
  set cancelBubble(value: boolean) {
    if (value) {
      this._state.propagationStopped = true;
    }
  }
  stopPropagation(): void {
    this._state.propagationStopped = true;
  }
  get isTrusted(): boolean {
    return false;
  }
}

export type Callback = (event: Event) => unknown;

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

let defaultMaxListeners = 10;

export function getDefaultMaxListeners(): number {
  return defaultMaxListeners;
}

export function setDefaultMaxListeners(n: number): void {
  defaultMaxListeners = n;
}

/** The state of an `EventTarget`: its listeners by type and the maximum snapshotted at creation. */
export class EventTargetState {
  events = new Map<string, Listeners>();
  maxListeners: number = defaultMaxListeners;
}

export interface EventListenerOptions {
  capture?: boolean;
}

export interface AddEventListenerOptions extends EventListenerOptions {
  once?: boolean;
  passive?: boolean;
  signal?: unknown;
}

/** Handle a thenable returned by an `EventTarget` listener, reading `.then` once. */
function handleListenerReturn(ret: unknown): void {
  if (ret !== null && (typeof ret === "object" || typeof ret === "function")) {
    const then: any = (ret as any).then;
    if (typeof then === "function") {
      Reflect.apply(then, ret, [
        undefined,
        (error: unknown) => {
          void Promise.reject(error);
        },
      ]);
    }
  }
}

let nextTargetId = 1;
const targetStates = new Map<number, EventTargetState>();

function hasTargetState(id: number | undefined): boolean {
  return id !== undefined && targetStates.has(id);
}

function targetStateById(id: number): EventTargetState {
  const state = targetStates.get(id);
  if (state === undefined) {
    throw coded(
      new TypeError('Value of "this" must be of type EventTarget'),
      "ERR_INVALID_THIS",
    );
  }
  return state;
}

function allocTargetState(maxListeners: number): number {
  const id = nextTargetId++;
  const state = new EventTargetState();
  state.maxListeners = maxListeners;
  targetStates.set(id, state);
  return id;
}

function releaseTargetIfIdle(id: number, state: EventTargetState): void {
  if (state.events.size === 0) {
    targetStates.delete(id);
  }
}

export function eventTargetState(target: EventTarget): EventTargetState {
  const id = target._etId;
  if (typeof id === "number" && hasTargetState(+id)) {
    return targetStateById(+id);
  }
  const state = new EventTargetState();
  state.maxListeners = target._maxListeners;
  return state;
}

export function setTargetMaxListeners(target: EventTarget, max: number): void {
  target._maxListeners = max;
  const id = target._etId;
  if (typeof id === "number" && hasTargetState(+id)) {
    targetStateById(+id).maxListeners = max;
  }
}

export class EventTarget {
  _etId: number | undefined = undefined;
  _maxListeners: number = defaultMaxListeners;

  addEventListener(type?: string, listener?, options?: unknown | null): void {
    if (!(this instanceof EventTarget)) {
      throw coded(
        new TypeError('Value of "this" must be of type EventTarget'),
        "ERR_INVALID_THIS",
      );
    }
    if (arguments.length < 2) {
      throw coded(
        new TypeError('The "type" and "listener" arguments must be specified'),
        "ERR_MISSING_ARGS",
      );
    }
    if (
      options !== undefined &&
      options !== null &&
      typeof options !== "boolean" &&
      typeof options !== "object" &&
      typeof options !== "function"
    ) {
      throw invalidArgType("options", "of type object or boolean", options);
    }
    const settings: any =
      options !== null && (typeof options === "object" || typeof options === "function")
        ? options
        : undefined;
    const once = settings !== undefined ? !!settings.once : false;
    const capture =
      typeof options === "boolean"
        ? !!options
        : settings !== undefined
          ? !!settings.capture
          : false;
    const passive = settings !== undefined ? !!settings.passive : false;
    if (settings !== undefined && settings.signal !== undefined) {
      throw new TypeError("The signal option of addEventListener is not supported");
    }
    if (typeof listener !== "function") {
      rejectListener(listener);
      return;
    }
    let id = this._etId;
    if (typeof id !== "number" || !hasTargetState(+id)) {
      id = allocTargetState(this._maxListeners);
      this._etId = id;
    }
    const targetState = targetStateById(+id);
    const name = `${type}`;
    let listeners = targetState.events.get(name);
    if (listeners === undefined) {
      listeners = new Listeners();
      targetState.events.set(name, listeners);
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
    added.once = once;
    added.passive = passive;
    added.previous = last;
    if (last === undefined) {
      listeners.first = added;
    } else {
      last.next = added;
    }
    listeners.size++;
  }

  removeEventListener(type?: string, listener?, options?: unknown | null): void {
    if (!(this instanceof EventTarget)) {
      throw coded(
        new TypeError('Value of "this" must be of type EventTarget'),
        "ERR_INVALID_THIS",
      );
    }
    if (arguments.length < 2) {
      throw coded(
        new TypeError('The "type" and "listener" arguments must be specified'),
        "ERR_MISSING_ARGS",
      );
    }
    if (typeof listener !== "function") {
      rejectListener(listener);
      return;
    }
    const id = this._etId;
    if (typeof id !== "number" || !hasTargetState(+id)) {
      return;
    }
    const numId = +id;
    const targetState = targetStateById(numId);
    const settings: any =
      options !== null && (typeof options === "object" || typeof options === "function")
        ? options
        : undefined;
    const capture =
      typeof options === "boolean"
        ? !!options
        : settings !== undefined
          ? settings.capture === true
          : false;
    const name = `${type}`;
    const listeners = targetState.events.get(name);
    if (listeners === undefined) {
      return;
    }
    for (let item = listeners.first; item !== undefined; item = item.next) {
      if (item.callback === listener && item.capture === capture) {
        listeners.remove(item);
        if (listeners.size === 0) {
          targetState.events.delete(name);
          releaseTargetIfIdle(numId, targetState);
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
  dispatchEvent(event: unknown): boolean {
    if (!(this instanceof EventTarget)) {
      throw coded(
        new TypeError('Value of "this" must be of type EventTarget'),
        "ERR_INVALID_THIS",
      );
    }
    if (!(event instanceof Event)) {
      throw invalidArgType("event", "an instance of Event", event);
    }
    const state = event._state;
    if (state.dispatching) {
      throw coded(
        new Error(`The event "${state.type}" is already being dispatched`),
        "ERR_EVENT_RECURSION",
      );
    }
    state.target = this;
    state.dispatching = true;
    const id = this._etId;
    if (typeof id === "number" && hasTargetState(+id)) {
      const numId = +id;
      const targetState = targetStateById(numId);
      const listeners = targetState.events.get(state.type);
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
              if (listeners.size === 0) {
                targetState.events.delete(state.type);
                releaseTargetIfIdle(numId, targetState);
              }
            }
            state.inPassiveListener = item.passive;
            try {
              const ret = item.callback.call(this, event);
              state.dispatching = false;
              handleListenerReturn(ret);
            } catch (error) {
              // Node rethrows it on the next tick; an unhandled rejection is reported as uncaught.
              void Promise.reject(error);
            }
            state.inPassiveListener = false;
          }
          item = next;
        }
      }
    }
    state.dispatching = false;
    return !event.defaultPrevented;
  }
}
