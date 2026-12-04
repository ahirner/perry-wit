export const listenerLimits = { maximum: 10 };

const states = new WeakMap();

export class Event {
    constructor(type: string, init: any = {}) {
        states.set(this, {
            type, cancelable: !!(init && init.cancelable), bubbles: !!(init && init.bubbles),
            composed: !!(init && init.composed), defaultPrevented: false,
            target: null, currentTarget: null, eventPhase: 0,
            stopped: false, immediate: false, passive: false,
        });
    }

    get type(): string { return states.get(this).type; }
    get cancelable(): boolean { return states.get(this).cancelable; }
    get bubbles(): boolean { return states.get(this).bubbles; }
    get composed(): boolean { return states.get(this).composed; }
    get defaultPrevented(): boolean { return states.get(this).defaultPrevented; }
    get target(): any { return states.get(this).target; }
    get currentTarget(): any { return states.get(this).currentTarget; }
    get eventPhase(): number { return states.get(this).eventPhase; }

    preventDefault() {
        const state = states.get(this);
        if (state.cancelable && !state.passive) state.defaultPrevented = true;
    }
    stopPropagation() { states.get(this).stopped = true; }
    stopImmediatePropagation() {
        const state = states.get(this);
        state.stopped = state.immediate = true;
    }
}

interface Listener {
    type: string;
    callback: any;
    capture: boolean;
    once: boolean;
    passive: boolean;
    removed: boolean;
}

function captures(options: any): boolean {
    return typeof options === "boolean" ? options : !!(options && options.capture);
}

export const targetStates = new WeakMap<EventTarget, { listeners: Listener[], maxListeners: number }>();

export class EventTarget {
    constructor() {
        const state = Object.create(null);
        state.listeners = [];
        state.maxListeners = listenerLimits.maximum;
        targetStates.set(this, state);
    }

    addEventListener(type: string, callback: any, options: any = false) {
        if (callback == null) return;
        const capture = captures(options);
        const state = targetStates.get(this)!;
        const list = state.listeners;
        for (const listener of list) {
            if (listener.type === type && listener.callback === callback && listener.capture === capture) return;
        }
        state.listeners = [...list, {
            type, callback, capture, once: !!(options && options.once),
            passive: !!(options && options.passive), removed: false,
        }];
    }

    removeEventListener(type: string, callback: any, options: any = false) {
        const capture = captures(options);
        const state = targetStates.get(this)!;
        const list = state.listeners;
        for (const listener of list) {
            if (listener.type === type && listener.callback === callback && listener.capture === capture) {
                listener.removed = true;
                const remaining = [];
                for (const entry of list) if (!entry.removed) remaining.push(entry);
                state.listeners = remaining;
                return;
            }
        }
    }

    dispatchEvent(event: any): boolean {
        const state = states.get(event);
        if (!state) throw new TypeError("Expected an Event");
        if (state.eventPhase !== 0) throw new Error("Event is already being dispatched");
        state.target = this;
        state.currentTarget = this;
        state.eventPhase = 2;
        try {
            for (let phase = 0; phase < 2 && !state.stopped; phase++) {
                const list = targetStates.get(this)!.listeners;
                const length = list.length;
                for (let i = 0; i < length && !state.immediate; i++) {
                    const listener = list[i]!;
                    if (listener.removed || listener.capture !== (phase === 0) || listener.type !== state.type) continue;
                    if (listener.once) this.removeEventListener(listener.type, listener.callback, listener.capture);
                    state.passive = listener.passive;
                    const callback = listener.callback;
                    if (typeof callback === "function") callback.call(this, event);
                    else callback.handleEvent(event);
                }
            }
        } finally {
            state.currentTarget = null;
            state.eventPhase = 0;
            state.passive = state.stopped = state.immediate = false;
        }
        return !state.defaultPrevented;
    }
}
