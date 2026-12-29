export {};

const source = {
  [Symbol.asyncIterator]() { return this; },
  [Symbol.iterator]() { throw new Error("sync fallback"); },
  async next() { return { done: false, value: 42 + arguments.length }; },
  async return(): Promise<{ done: boolean; value: number }> { console.log("close"); throw new Error("close"); },
};
for (const abrupt of [false, true]) {
  try {
    for await (const value of source) {
      console.log("value", value);
      if (abrupt) throw new Error("body");
      break;
    }
  } catch (error) { console.log("caught", (error as Error).message); }
}

async function* forward() {
  try { yield* source; }
  catch (error) { yield (error as Error).message; }
}
const forwarded = forward();
console.log("missing throw", (await forwarded.next()).value, (await forwarded.throw(1)).value);

async function promisedValue(reject: boolean) {
  if (reject) throw "rejected";
  return 7;
}
const returnValue = Promise.resolve(42);
async function* promisedValues(reject: boolean) {
  try {
    yield* {
      [Symbol.asyncIterator]() { return this; },
      async next() { return { done: false, value: promisedValue(reject) }; },
      async return() { return { done: true, value: returnValue }; },
    };
  } finally { yield 11; }
}
for (const reject of [false, true]) {
  const values: AsyncGenerator<unknown, unknown> = promisedValues(reject);
  const step: any = await values.next();
  console.log("delegated promise", step.value instanceof Promise, await step.value.catch((reason: string) => reason));
  const pending = await values.return(3);
  const final = await values.next();
  console.log("delegated return", pending.value, final.done, final.value === returnValue, Object.keys(final).join(","));
}

function* values() {
  try { yield Promise.resolve(7); yield Promise.reject("rejected"); }
  finally { console.log("sync closed"); }
}
try {
  for await (const value of values()) console.log("sync value", value);
} catch (error) { console.log("sync rejection", error); }

let wake = (_value: number) => {};
const gate = new Promise<number>(resolve => { wake = resolve; });
async function* sequence() {
  try {
    yield await gate;
    yield* [2];
    yield 3;
  } finally { yield 4; }
}
function sequenceFrom(start: number) {
  class Sequence {
    async *[Symbol.asyncIterator]() { yield start; yield* sequence(); }
  }
  return new Sequence();
}
const original = sequenceFrom(0);
const other = sequenceFrom(9);
const iterator = original[Symbol.asyncIterator]();
console.log("class start", (await iterator.next()).value, (await other[Symbol.asyncIterator]().next()).value);
const first = iterator.next();
const second = iterator.next();
wake(1);
console.log("queued", (await second).value, (await first).value);
console.log("delegated", (await iterator.next()).value, (await iterator.next()).value, (await iterator.next()).done);

async function* inner() {
  try { yield* [1, 2]; return 0; }
  finally { yield 3; }
}
async function* outer() {
  try { return yield* inner(); }
  finally { yield 4; }
}
const closing = outer();
await closing.next();
console.log("closing", (await closing.return(5)).value, (await closing.next()).value,
  (await closing.next()).value, (await closing.next()).done);

async function* rows() {
  type Row = { id: number };
  class Entry {
    row: Row;
    constructor(id: number) { this.row = { id }; return; }
  }
  const entry = new Entry(40);
  yield { get id() { return entry.row.id + 2; } };
}
const dynamicRows: any = rows();
const row = dynamicRows.next();
console.log("local row", row instanceof Promise, Object.getPrototypeOf(row) === Promise.prototype,
  await row.then((step: any) => step.value.id));

async function* cells(): AsyncGenerator<number[] | number, void, number[]> {
  const values = [1];
  const before = values[0];
  const sent = yield await Promise.resolve(values);
  (sent as any)[0] = undefined;
  yield before;
  yield values[0];
}
const left = cells(), right = cells();
const saved: any = (await left.next()).value;
const fresh: any = (await right.next()).value;
saved[0] = undefined;
const passed = [2];
console.log("frame", saved === fresh, fresh[0], (await left.next(passed)).value,
  passed[0], (await left.next()).value);

async function* recover() {
  try { return Promise.reject("rejected return"); }
  catch (error) { yield error; }
}
console.log("recovered", (await recover().next()).value);

async function* responseValues() {
  const response = await Promise.resolve(new Response("body", { headers: { "x-id": "42" } }));
  yield response.headers.get("x-id");
  yield await response.text();
  const stream = new Response("A").body!;
  for await (const chunk of stream) yield chunk[0];
  yield stream.locked;
  const reader = new Response("B").body!.getReader();
  const read = await reader.read();
  yield Object.getPrototypeOf(read) === Object.prototype;
  yield Object.prototype.toString.call(read);
  yield Object.keys(read).join(",");
  yield read.value!.length;
  yield read.value![0];
  yield (await reader.read()).done;
  reader.releaseLock();
}
for await (const item of responseValues()) console.log("resumed", item);

const holder: any = Object.create(null);
holder.body = new Response("C").body;
for await (const chunk of holder.body) {
  console.log("boxed stream", chunk[0], holder.body.locked);
  break;
}
console.log("released", holder.body.locked);

async function* echo(): AsyncGenerator<number, number, number> {
  try { const sent = yield 1; yield sent; }
  catch (reason) { yield (reason as number) + 1; }
  throw new Error("generator failed");
}
const messages = echo();
console.log("receiver", (await Reflect.apply(iterator.next, messages, [])).value,
  Object.getPrototypeOf(messages) === echo.prototype, Object.hasOwn(messages, "next"));
const incompatible = Reflect.apply(messages.next, {}, []);
try { await incompatible; } catch (reason) { console.log("incompatible", reason instanceof TypeError); }
console.log("sent", (await messages.next(7)).value, (await messages.throw(8)).value);
try { await messages.next(); } catch (reason) { console.log((reason as Error).message); }
const closed: any = messages;
console.log("completed", (await closed.next()).done, await closed.return(10).then((step: any) => step.value));
console.log("rejected", await closed.throw("reason").catch((reason: string) => reason));
console.log("cleanup", await closed.next().finally(() => Promise.reject("cleanup failed")).catch((e: string) => e));

{
  const five = () => 5;
  const single: Promise<() => number> = Promise.resolve(() => 1);
  const jobs = [Promise.resolve(() => 2), Promise.resolve(five)];
  const held = new Map([["job", { run: Promise.resolve(() => 3) }]]);
  const calls = [(await single)(), (await held.get("job")!.run)()];
  for (const job of jobs) calls.push((await job)());
  for (const run of await Promise.all([Promise.resolve(() => 4)])) calls.push(run());
  console.log("promised functions", calls.join());
}
