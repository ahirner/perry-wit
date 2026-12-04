import { targetStates, listenerLimits } from "perry:globals";

function invalidArgument(message: string): never {
    const error: any = new TypeError(message);
    error.code = "ERR_INVALID_ARG_TYPE";
    throw error;
}

function checkLimit(value: any) {
    if (typeof value !== "number") invalidArgument("Expected a numeric listener limit");
    if (!(value >= 0)) {
        const error: any = new RangeError("Invalid maximum listener count");
        error.code = "ERR_OUT_OF_RANGE";
        throw error;
    }
}

const emitterLimits = new WeakMap();

export class EventEmitter {
    private _events: any = Object.create(null);
    constructor() { emitterLimits.set(this, undefined); }

    static listenerCount(emitter: EventEmitter, event: any): number { return emitter.listenerCount(event); }

    getMaxListeners(): number { return emitterLimits.get(this) ?? listenerLimits.maximum; }
    setMaxListeners(limit: any) { checkLimit(limit); emitterLimits.set(this, limit); return this; }

    private add(type: any, callback: any, once: boolean, prepend: boolean) {
        if (typeof callback !== "function") invalidArgument("Expected a listener function");
        const entry = { callback, once, fired: false };
        const list = this._events[type];
        if (!list) this._events[type] = [entry];
        else this._events[type] = prepend ? [entry, ...list] : [...list, entry];
        return this;
    }
    on(type: any, callback: any) { return this.add(type, callback, false, false); }
    addListener(type: any, callback: any) { return this.on(type, callback); }
    once(type: any, callback: any) { return this.add(type, callback, true, false); }
    prependListener(type: any, callback: any) { return this.add(type, callback, false, true); }
    prependOnceListener(type: any, callback: any) { return this.add(type, callback, true, true); }

    private remove(type: any, entry: any) {
        const list = this._events[type];
        if (!list) return;
        const kept: any[] = [];
        for (const other of list) if (other !== entry) kept.push(other);
        if (kept.length) this._events[type] = kept;
        else delete this._events[type];
    }
    removeListener(type: any, callback: any) {
        if (typeof callback !== "function") invalidArgument("Expected a listener function");
        const list = this._events[type];
        if (list) {
            for (let i = list.length - 1; i >= 0; i--) {
                const entry = list[i];
                if (entry.callback === callback) { this.remove(type, entry); break; }
            }
        }
        return this;
    }
    off(type: any, callback: any) { return this.removeListener(type, callback); }
    removeAllListeners(type?: any) {
        if (arguments.length === 0) this._events = Object.create(null);
        else delete this._events[type];
        return this;
    }

    emit(type: any, ...args: any[]): boolean {
        const entries = this._events[type];
        if (!entries) {
            if (type !== "error") return false;
            const cause: any = args[0];
            if (cause instanceof Error) throw cause;
            const error: any = new Error("Unhandled error.");
            error.code = "ERR_UNHANDLED_ERROR";
            error.context = cause;
            throw error;
        }
        for (const entry of entries) {
            if (entry.once) {
                if (entry.fired) continue;
                entry.fired = true;
                this.remove(type, entry);
            }
            const listener = entry.callback;
            listener.apply(this, args);
        }
        return true;
    }

    listeners(type: any): any[] {
        const audience: any[] = [];
        const entries = this._events[type];
        if (entries) for (const entry of entries) audience.push(entry.callback);
        return audience;
    }
    listenerCount(type: any, listener?: any): number {
        const entries = this._events[type];
        if (!entries) return 0;
        if (typeof listener !== "function") return entries.length;
        let count = 0;
        for (const entry of entries) if (entry.callback === listener) count++;
        return count;
    }
    eventNames(): any[] { return Reflect.ownKeys(this._events); }
}

export function listenerCount(emitter: EventEmitter, type: any) { return emitter.listenerCount(type); }
export function getEventListeners(target: any, type: any): any[] {
    if (typeof target?.listeners === "function") return target.listeners(type);
    const state = targetStates.get(target);
    if (!state) return invalidArgument("Expected an EventEmitter or EventTarget");
    const callbacks: any[] = [];
    for (const listener of state.listeners) if (listener.type === type) callbacks.push(listener.callback);
    return callbacks;
}
export function getMaxListeners(target: any): number {
    if (!emitterLimits.has(target) && !targetStates.has(target)) return invalidArgument("Expected an EventEmitter or EventTarget");
    return targetStates.get(target)?.maxListeners ?? emitterLimits.get(target) ?? listenerLimits.maximum;
}
export function setMaxListeners(limit: any = listenerLimits.maximum, ...targets: any[]) {
    checkLimit(limit);
    if (!targets.length) { listenerLimits.maximum = limit; return; }
    for (const target of targets) {
        const state = targetStates.get(target);
        if (state) state.maxListeners = limit;
        else if (emitterLimits.has(target)) emitterLimits.set(target, limit);
        else invalidArgument("Expected an EventEmitter or EventTarget");
    }
}
export function once(emitter: any, type: any): Promise<any[]> {
    return new Promise((resolve, reject) => {
        if (targetStates.has(emitter)) {
            emitter.addEventListener(type, (event: any) => resolve([event]), { once: true });
            return;
        }
        function received(...args: any[]) {
            if (type !== "error") emitter.off("error", failed);
            resolve(args);
        }
        function failed(error: any) { emitter.off(type, received); reject(error); }
        emitter.once(type, received);
        if (type !== "error") emitter.once("error", failed);
    });
}
Object.defineProperty(EventEmitter, "defaultMaxListeners", {
    enumerable: true,
    get() { return listenerLimits.maximum; },
    set(value: number) { checkLimit(value); listenerLimits.maximum = value; },
});
export { EventEmitter as default };
