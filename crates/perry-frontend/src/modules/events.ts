export class Event {
    readonly cancelable: boolean;
    readonly bubbles: boolean;
    readonly composed: boolean;
    defaultPrevented = false;
    target: any = null;
    currentTarget: any = null;
    eventPhase = 0;
    stopped = false;
    immediate = false;
    passive = false;

    constructor(public readonly type: string, init: any = {}) {
        this.cancelable = !!init.cancelable;
        this.bubbles = !!init.bubbles;
        this.composed = !!init.composed;
    }

    preventDefault() { if (this.cancelable && !this.passive) this.defaultPrevented = true; }
    stopPropagation() { this.stopped = true; }
    stopImmediatePropagation() { this.stopped = this.immediate = true; }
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

export class EventTarget {
    private listeners: Listener[] = [];

    addEventListener(type: string, callback: any, options: any = false) {
        if (callback == null) return;
        const capture = captures(options);
        for (const listener of this.listeners) {
            if (listener.type === type && listener.callback === callback && listener.capture === capture) return;
        }
        this.listeners.push({
            type, callback, capture, once: !!(options && options.once),
            passive: !!(options && options.passive), removed: false,
        });
    }

    removeEventListener(type: string, callback: any, options: any = false) {
        const capture = captures(options);
        for (const listener of this.listeners) {
            if (listener.type === type && listener.callback === callback && listener.capture === capture) {
                listener.removed = true;
                this.listeners = this.listeners.filter(other => !other.removed);
                return;
            }
        }
    }

    dispatchEvent(event: any): boolean {
        if (!(event instanceof Event)) throw new TypeError("Expected an Event");
        if (event.eventPhase !== 0) throw new Error("Event is already being dispatched");
        event.target = this;
        event.currentTarget = this;
        event.eventPhase = 2;
        try {
            for (let phase = 0; phase < 2 && !event.stopped; phase++) {
                const list = this.listeners;
                const length = list.length;
                for (let i = 0; i < length && !event.immediate; i++) {
                    const listener = list[i]!;
                    if (listener.removed || listener.capture !== (phase === 0) || listener.type !== event.type) continue;
                    if (listener.once) this.removeEventListener(listener.type, listener.callback, listener.capture);
                    event.passive = listener.passive;
                    const callback = listener.callback;
                    if (typeof callback === "function") callback.call(this, event);
                    else callback.handleEvent(event);
                }
            }
        } finally {
            event.currentTarget = null;
            event.eventPhase = 0;
            event.passive = event.stopped = event.immediate = false;
        }
        return !event.defaultPrevented;
    }
}
