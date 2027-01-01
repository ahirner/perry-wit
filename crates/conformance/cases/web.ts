// Headers, Response and Request values, body JSON, aborted timers, Error values, settled promises,
// EventTarget and node:events.
import events, { EventEmitter, getEventListeners, getMaxListeners, listenerCount, once, setMaxListeners } from "node:events";
import { setTimeout } from "node:timers/promises";

const binary = "\x00\xff";
console.log(btoa(binary), atob(" AP8=\n") === binary, atob("/x").charCodeAt(0), btoa(""));
for (const text of ["A", "ab=", "=AAA", "AA=A", "AA===", "S\vE="]) {
  try { console.log(atob(text)); }
  catch (error) { console.log(error instanceof DOMException, error instanceof Error && error.name); }
}
try { btoa("€"); }
catch (error) { console.log(error instanceof DOMException, error instanceof Error && error.name); }

const url64 = { alphabet: "base64url", omitPadding: true } as const;
const decoded = Uint8Array.fromBase64(" -_8\n", url64);
console.log(decoded.toBase64(), decoded.toBase64(url64));
console.log(decoded.toBase64(JSON.parse('{"alphabet":"base64url","omitPadding":1}')),
  Uint8Array.fromBase64(JSON.parse('"YQ=="'), undefined).toBase64());
for (const options of [JSON.parse('{"alphabet":"other"}'), JSON.parse('{"lastChunkHandling":3}'), JSON.parse("null")]) {
  try { console.log(Uint8Array.fromBase64("YQ==", options).length); }
  catch (error) { console.log(error instanceof TypeError); }
}
class Base64Settings {
  calls = "";
  valid: boolean;
  constructor(valid: boolean) { this.valid = valid; }
  get alphabet(): "base64url" {
    this.calls += "a";
    if (!this.valid) return JSON.parse('"other"');
    return "base64url";
  }
  get omitPadding() { this.calls += "p"; return true; }
  get lastChunkHandling(): "loose" { this.calls += "t"; return "loose"; }
}
const settings = new Base64Settings(true);
const target = new Uint8Array(2);
console.log(decoded.toBase64(settings), Uint8Array.fromBase64("-_8", settings).toBase64(),
  target.setFromBase64("-_8", settings).written, settings.calls);
const invalidSettings = new Base64Settings(false);
try { decoded.toBase64(invalidSettings); }
catch (error) { console.log(error instanceof TypeError, invalidSettings.calls); }
for (const size of [0, 1, 2, 3, 4, 5]) {
  const backing = new Uint8Array(7).fill(9);
  const dest = backing.subarray(1, 1 + size);
  const counts = dest.setFromBase64(" YWJj ZA== ");
  console.log(size, counts.read, counts.written, backing.toBase64());
}
for (const lastChunkHandling of ["loose", "strict", "stop-before-partial"] as const) {
  for (const text of ["YQ", "YR==", "YQ=", "YWJj!", "YWJj  YQ", "AA-_"]) {
    const dest = new Uint8Array(8);
    try {
      const counts = dest.setFromBase64(text, { lastChunkHandling });
      console.log(counts.read, counts.written, Uint8Array.fromBase64(text, { lastChunkHandling }).toBase64());
    } catch (error) { console.log(error instanceof SyntaxError, dest.toBase64()); }
  }
}

const h = new Headers({ "X-A": " one " });
h.append("x-a", "twé");
console.log(h.get("X-A"), h.has("x-b"), h.get("x-b") === null);
try {
  h.append("bad name", "v");
} catch (e) {
  if (e instanceof TypeError) console.log(e.message);
}
const r = new Response("hé", { status: 404, statusText: "Nope", headers: h });
console.log(r.status, r.ok, r.statusText, r.headers.get("content-type"), r.headers.get("x-a"));
console.log(await r.text(), r.bodyUsed);
try {
  await r.bytes();
} catch (e) {
  if (e instanceof TypeError) console.log(e.message);
}
try {
  new Response(null, { status: 99 });
} catch (e) {
  if (e instanceof RangeError) console.log(e.message);
}
function responseInitError(statusText: string) {
  let visits = 0;
  try {
    new Response(null, { statusText, status: 0, headers: { marker: String(++visits) } });
  } catch (error) {
    console.log(error instanceof TypeError, error instanceof RangeError, visits);
  }
}
responseInitError("bad\n");
responseInitError("Ā");
const q = new Request("HTTPS://Example.TEST:443/a b?x#frag", { method: "post", body: "x" });
console.log(q.method, q.url, q.headers.get("content-type"));
const g = new Request("https://example.test", { method: "patch" });
console.log(g.method, g.url, (await g.bytes()).length, g.bodyUsed);
try {
  new Request("https://example.test", { method: "GET", body: "x" });
} catch (e) {
  if (e instanceof TypeError) console.log(e.message);
}
try {
  new Request("nope");
} catch (e) {
  if (e instanceof TypeError) console.log(e.message);
}
const loose: Record<string, any> = {
  bytes: new Uint8Array([104, 105]),
  text: "hé",
  absent: null,
  count: 5,
  init: { status: 201, headers: { "x-count": 1 } },
};
for (const key of ["bytes", "text", "absent", "count"]) {
  const response = new Response(loose[key], loose.init);
  const request = new Request("https://example.test", { method: "POST", body: loose[key], headers: loose.init.headers });
  console.log(key, response.status, response.headers.get("x-count"), response.headers.get("content-type"), await response.text());
  console.log(request.headers.get("x-count"), request.headers.get("content-type"), await request.text());
}
function textOrBytes(text: boolean): string | Uint8Array<ArrayBuffer> { return text ? "text" : new Uint8Array([98]); }
console.log(await new Response(textOrBytes(true)).text(), await new Response(textOrBytes(false)).text());
console.log(crypto.getRandomValues(loose.bytes as Uint8Array<ArrayBuffer>) === loose.bytes);
console.log(new Headers([["x-a", "1"], ["x-a", "2"]]).get("x-a"), Response.json({ a: 1 }, loose.init).status);

// Object spreads over JSON values, property order, `json()` and array destructuring.
const a = JSON.parse('{"b":1,"2":[1],"1":true,"b":3,"x":{"z":null,"10":"t"}}');
const list = JSON.parse("[7,8]");
console.log(JSON.stringify({ ...a, ...list, x: "y", n: null, ...JSON.parse('"hé"'), ...JSON.parse("5"), u: a.missing, b: false }));
console.log(JSON.stringify(a), JSON.stringify(JSON.parse('{"4294967295":1,"4294967294":2,"01":3,"0":4}')));
const merged = { ...a.x, ...JSON.parse('{"z":2}'), count: 3, ok: true };
const z: number = merged.z;
console.log(JSON.stringify(merged), z, typeof merged.count);
let order = 0;
const ordered = { ...JSON.parse("{}"), first: (order = order + 1), second: (order = order + 1), nil: null };
console.log(JSON.stringify(ordered), order);
const words = new Int32Array([1, 2]);
const readView = new Uint8Array(words.buffer);
const byob = new Response(new Uint8Array([9])).body!.getReader({mode: "byob"});
try {
  Array.from(words, (value, index) => {
    if (index === 0) { void byob.read(readView); }
    console.log("copy before transfer", index, value);
    return value;
  });
} catch (error) {
  console.log("detached iterator", (error as Error).name);
}
const body = new Response('{"k":[1,2.5e-3]}');
console.log(JSON.stringify(await body.json()), body.bodyUsed);
try {
  await new Response('{"k":').json();
} catch (e) {
  if (e instanceof Error) console.log("rejected");
}
// @ts-expect-error destructuring reads past the two settled values.
const [first, second, third] = await Promise.all([new Response("[1]").json(), new Response('{"v":2}').json()]);
console.log(JSON.stringify({ ...first, ...second }), third === undefined);
const numeric = JSON.parse('{"0":0,"41":1,"82":2,"22":3,"63":4,"3":5,"44":6,"85":7,"25":8,"66":9,"6":10,"47":11,"88":12,"28":13,"69":14,"9":15,"50":16,"91":17,"31":18,"72":19,"12":20,"53":21,"94":22,"34":23,"75":24,"15":25,"56":26,"97":27,"37":28,"78":29,"18":30,"59":31,"100":32,"40":33,"81":34,"21":35,"62":36,"2":37,"43":38,"84":39}');
console.log(JSON.stringify(numeric));

// Aborting cancels the timer and rejects it; an aborted signal rejects a new timer at once.
const c = new AbortController();
const signal: any = c.signal;
console.log("signal", signal === c.signal, signal === c, signal instanceof AbortSignal,
  Object.getPrototypeOf(signal) === AbortSignal.prototype, typeof signal.abort);
console.log(Object.prototype.toString.call(c), Object.prototype.toString.call(signal),
  Object.getPrototypeOf(signal)[Symbol.toStringTag]);
const t = setTimeout(50, 7, { signal: c.signal });
console.log(signal.aborted);
c.abort();
try {
  await t;
  console.log("resolved");
} catch (e) {
  if (e instanceof Error) console.log("rejected", e.message, signal.aborted);
}
const d = new AbortController();
console.log(await setTimeout(1, 8, { signal: d.signal }));
d.abort();
try {
  await setTimeout(1, 9, { signal: c.signal });
} catch (e) {
  console.log("pre-aborted");
}

// Error names and causes, plain values among combinator inputs, and error spreads.
const plain = new Error("plain");
const typed = new TypeError("bad", { cause: "root" });
const range = new RangeError("far", { cause: "distance" });
console.log(plain.name, plain.message, plain.cause === undefined, typed.name, typed.cause, range.name, range.cause);
const values = await Promise.all([Promise.resolve(1), 2, 3]);
console.log(values.length, values[0], values[1], values[2]);
const raced = await Promise.race([4, 5]);
const settled = await Promise.allSettled([6, Promise.reject(typed)]);
console.log(raced, settled[0].status, settled[1].status, settled[1].status === "rejected" && settled[1].reason === typed);
try {
  throw typed;
} catch (e) {
  console.log(e === typed, JSON.stringify({ ...typed, extra: 1 }));
}

function childPath(address: string): string {
  const url = new URL(address);
  let prefix = url.pathname.endsWith("/") ? url.pathname.slice(0, -1) : url.pathname;
  prefix += "/child";
  return prefix;
}
console.log(childPath("https://example.test/a/"), childPath("https://example.test/b"));

const params = new URLSearchParams("?key=one+two&%6Bey=three%23&literal=#&bad=%FF");
params.append("key", "four");
console.log(params.get("key"), params.getAll("key").join("|"), params.get("literal"), params.get("bad"));
console.log(params.get("missing") === null, params.getAll("missing").length, new URLSearchParams().get("x"));
const linked = new URL("https://example.test/?key=a+b#anchor");
linked.searchParams.append("key", "c d");
console.log(linked.searchParams.getAll("key").join("|"), linked.href);
const address: any = [linked, null][0];
console.log(address.host, address.searchParams.get("key"), "href" in address);
Object.defineProperty(address, "host", { value: "own" });
console.log(linked.host, linked.hostname, address.host);

// EventTarget: registration order, duplicates, `once`, removal by identity and `this`.
const eventLog: string[] = [];
const eventTarget = new EventTarget();
const sharedListener = (event: Event) => { eventLog.push(`shared ${event.type}`); };
function makeListener(n: number) {
  return () => { eventLog.push(`made ${n}`); };
}
const madeOne = makeListener(1);
eventTarget.addEventListener("x", sharedListener);
eventTarget.addEventListener("x", sharedListener);
eventTarget.addEventListener("x", madeOne);
eventTarget.addEventListener("x", makeListener(2), { once: true });
eventTarget.addEventListener("x", function (this: EventTarget, event: Event) {
  eventLog.push(`plain ${this === eventTarget} ${event.target === eventTarget} ${event.eventPhase}`);
});
console.log("event-target", eventTarget.dispatchEvent(new Event("x")), eventLog.join(","));
eventLog.splice(0);
eventTarget.removeEventListener("x", makeListener(1));
eventTarget.removeEventListener("x", sharedListener, true);
eventTarget.removeEventListener("x", madeOne);
eventTarget.dispatchEvent(new Event("x"));
console.log("event-target-removed", eventLog.join(","));
const cancelable = new Event("c", { cancelable: true });
eventTarget.addEventListener("c", (event: Event) => {
  event.preventDefault();
  event.stopImmediatePropagation();
});
eventTarget.addEventListener("c", () => { eventLog.push("after stop"); });
console.log("event-cancel", eventTarget.dispatchEvent(cancelable), cancelable.defaultPrevented,
  eventTarget.dispatchEvent(new Event("c")), eventLog.includes("after stop"));
try {
  eventTarget.addEventListener("x", 1 as unknown as () => void);
} catch (error) {
  console.log("event-target-reject", (error as Error & { code?: string }).code, (error as Error).message);
}

// node:events: order, once, removal, counts, names, maxima and unhandled errors.
const emitter = new EventEmitter();
const emitted: unknown[] = [];
const onValue = (value: unknown) => { emitted.push(value); };
emitter.on("x", onValue);
emitter.prependListener("x", () => { emitted.push("first"); });
emitter.once("x", (...args: unknown[]) => { emitted.push(args.length); });
emitter.on("2", () => { emitted.push("index"); });
console.log("emitter", emitter.emit("x", 7, 8), emitter.emit("x", 9), emitter.emit("none"),
  JSON.stringify(emitted), emitter.listenerCount("x"), emitter.listenerCount("x", onValue));
console.log("emitter-names", emitter.eventNames().join(","), listenerCount(emitter, "x"),
  events.listenerCount(emitter, "2"), getEventListeners(emitter, "x").length,
  getEventListeners(eventTarget, "c").length);
emitter.off("x", onValue);
emitter.removeAllListeners("2");
console.log("emitter-removed", emitter.listenerCount("x"), emitter.eventNames().join(","));
const typedError = new TypeError("typed");
for (const emit of [
  () => new EventEmitter().emit("error"),
  () => new EventEmitter().emit("error", "boom"),
  () => new EventEmitter().emit("error", 42),
  () => new EventEmitter().emit("error", typedError),
]) {
  try {
    emit();
  } catch (error) {
    console.log("emitter-unhandled", (error as Error & { code?: string }).code, (error as Error).message,
      error === typedError);
  }
}
setMaxListeners(4, eventTarget);
const limited = new EventEmitter().setMaxListeners(7);
const defaultMax = events.defaultMaxListeners;
setMaxListeners(3);
console.log("emitter-max", getMaxListeners(eventTarget), getMaxListeners(limited),
  new EventEmitter().getMaxListeners(), events === EventEmitter);
setMaxListeners(defaultMax);
for (const run of [() => setMaxListeners(-1), () => setMaxListeners(1, {} as unknown as EventEmitter), () => emitter.on("x", null as unknown as () => void)]) {
  try {
    run();
  } catch (error) {
    console.log("emitter-reject", (error as Error & { code?: string }).code, (error as Error).message);
  }
}
const pending = once(emitter, "ready");
emitter.emit("ready", "a", 1);
console.log("emitter-once", JSON.stringify(await pending), emitter.listenerCount("error"));
const failing = once(emitter, "later");
emitter.emit("error", new Error("failed"));
try {
  await failing;
} catch (error) {
  console.log("emitter-once-reject", (error as Error).message, emitter.listenerCount("later"));
}
{
  const address = new URL("https://a.example/x");
  address.pathname = "/typed";
  const typed = address.href;
  (address as any)["path" + "name"] = "/computed";
  const { get, set } = Object.getOwnPropertyDescriptor(URL.prototype, "pathname")!;
  const computed = address.href;
  set!.call(address, "/called");
  console.log("url-pathname", typed, computed, get!.call(address), get!.name, set!.name, set!.length);
  (address as any).toString = () => "https://b.example/own";
  console.log("url-own-text", new URL(address).href, address.href);
}
{
  const headers = new Headers({ ...await Promise.resolve({ b: "2" }), a: "1" });
  headers.append("b", "3");
  headers.append("Set-Cookie", "x");
  headers.append("set-cookie", "y");
  const seen: string[] = [];
  headers.forEach((value, name, all) => seen.push(name + value + (all === headers)));
  for (const [name, value] of headers) seen.push(name + value);
  console.log("header-lists", seen.join(), JSON.stringify([...headers.entries()]), [...headers.keys()].join(), [...headers.values()].join());
  headers.forEach((_, name) => name === "a" && headers.append("aa", "4"));
  for (const name of headers.keys()) headers.delete(name);
  console.log("header-changes", [...headers].join());
  const sent = await new Response("23").arrayBuffer();
  const asked = await new Request("https://example.test", { method: "POST", body: "é" }).arrayBuffer();
  console.log("body-buffers", sent.byteLength, new Uint8Array(asked).join(), sent instanceof ArrayBuffer);
  const silent = new ReadableStream<Uint8Array>();
  const before = silent.locked;
  const reader = silent.getReader();
  const pending = reader.read();
  await reader.cancel();
  console.log("empty-stream", before, silent.locked, (await pending).done);
  const { done, value } = await new Response("").body!.getReader().read();
  console.log("empty-body", done, value === undefined);
}
