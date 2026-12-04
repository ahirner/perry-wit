import events, { EventEmitter, once, getEventListeners, getMaxListeners, setMaxListeners } from "node:events";
import alias from "events";

const emitter = new EventEmitter();
let trace = "";
function removed(value: string) { trace += "R" + value; }
function next(value: string) { trace += "N" + value; }
emitter.on("x", function (this: EventEmitter, value: string) {
    trace += (this === emitter ? "A" : "?") + value;
    emitter.off("x", removed);
    emitter.on("x", next);
});
emitter.on("x", removed);
emitter.once("x", () => { trace += "1"; emitter.emit("x", "2"); });
emitter.emit("x", "0");
console.log(trace, emitter.listenerCount("x", next), alias === events);
emitter.prependOnceListener("x", next);
emitter.removeListener("x", next);
console.log(emitter.listeners("x")[0] === next, emitter.listenerCount("x", next));

const pending = once(emitter, "done");
emitter.emit("done", "ok", 4);
console.log(JSON.stringify(await pending), emitter.listenerCount("error"));
const failed = once(emitter, "another");
const error = new Error("failed");
emitter.emit("error", error);
try { await failed; } catch (reason) { console.log(reason === error, emitter.listenerCount("another")); }

const target = new EventTarget();
setMaxListeners(4, target, emitter);
const waiting = once(target, "open");
console.log(getEventListeners(target, "open").length, getMaxListeners(target), getMaxListeners(emitter));
const event = new Event("open");
target.dispatchEvent(event);
console.log((await waiting)[0] === event, getEventListeners(target, "open").length);

const previous = events.defaultMaxListeners;
const earlier = new EventTarget();
events.defaultMaxListeners = 3;
console.log(getMaxListeners(earlier), getMaxListeners(new EventTarget()), new EventEmitter().getMaxListeners());
events.defaultMaxListeners = previous;

const left = Symbol("same"), right = Symbol("same");
emitter.removeAllListeners();
emitter.once(left, next);
emitter.once(right, next);
console.log(emitter.eventNames()[0] === left, emitter.eventNames()[1] === right, emitter.emit(left, "a"), emitter.emit(left), emitter.listenerCount(right));
