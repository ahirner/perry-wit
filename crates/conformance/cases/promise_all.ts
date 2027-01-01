import { setTimeout } from 'node:timers/promises';

async function task(value: number): Promise<number> {
  await setTimeout(3 - value);
  return value;
}

const first = task(1);
const second = task(2);
const values: number[] = await Promise.all([first, second]);
const output = JSON.stringify(values);
if (typeof output === 'string') console.log(output);
const observedAgain = await first;
if (observedAgain === 1) console.log('REPEATED_OBSERVATION_OK');

const empty: Promise<number>[] = [];
console.log("empty", (await Promise.all(empty)).length);
console.log("typeof", typeof values[0], typeof output, typeof values[3], typeof JSON.parse("[1]"));

const callbacks = [async () => 1, () => 2];
for (const callback of callbacks) console.log("callback result", typeof callback());

const read = Symbol("read");
const source = {
  async [read]() {
    await setTimeout(1);
    return { value: 42, done: false };
  },
};
const pending = Reflect.apply(source[read], source, []);
const step = await pending;
console.log("boxed fulfillment", step.value, step.done, (await pending) === step);

const payload = [2];
const accepted = Promise.resolve(payload);
const rejected = Promise.reject("saved");
rejected.catch(() => {});
const inputs = [accepted, rejected, accepted];
const results = await Promise.allSettled(inputs);
if (results[0].status !== "fulfilled" || results[1].status !== "rejected" || results[2].status !== "fulfilled") {
  throw new Error("unexpected settlement");
}
const saved: (number | undefined)[] = results[0].value;
saved[0] = undefined;
console.log("settled", payload[0], results[2].value === payload, results[1].reason);
console.log("entries", results[0] !== results[2], Object.keys(results[0]).join(), Object.keys(results[1]).join());
try {
  await Promise.all(inputs);
} catch (reason) {
  console.log("all", reason);
}
console.log("race", (await Promise.race(inputs)) === payload, inputs[0] === accepted, inputs[1] === rejected);

const row = [9];
let finish!: (value: number[]) => void;
const inner = new Promise<number[]>(resolve => { finish = resolve; });
const outer = new Promise<number[]>((resolve, reject) => {
  resolve(inner);
  reject("too late");
});
finish(row);
const alias: (number | undefined)[] = await outer;
alias[0] = undefined;
console.log("adopted", outer !== inner, alias === row, row[0]);

async function rethrow() { return Promise.reject(row); }
try {
  await rethrow();
} catch (reason) {
  if (Array.isArray(reason)) reason[0] = 42;
}
console.log("rejected", row[0]);

function keepPromise(value: Promise<number[]>): Promise<number[]> { return value; }
const fromThenable = Promise.resolve({ then(resolve: (x: number[]) => void) { resolve(row); } });
const view: Promise<number[]> = keepPromise(fromThenable);
console.log("promise view", view === fromThenable, (await view) === row);

const P: any = Promise;
const target = [4];
const viaConstructor = new P((resolve: (x: number[]) => void) => resolve(target));
console.log("constructor", P[Symbol.species] === P, P.resolve(viaConstructor) === viaConstructor);
const borrowed = viaConstructor.constructor.all;
const forwarded = await borrowed.call(P, [viaConstructor, viaConstructor]);
forwarded[0][0] = undefined;
console.log("borrowed", forwarded[1] === target, target[0]);
for (const invoke of [() => P(() => {}), () => new P(1)]) {
  try { invoke(); } catch (error) { console.log("invalid", error instanceof TypeError); }
}

let order = "";
function Capability(executor: any) {
  order += "C";
  executor((results: any) => {
    order += "D";
    console.log("protocol", results[0].value, results[1].reason);
  }, (reason: any) => { order += reason; });
}
Object.defineProperty(Capability, "resolve", {
  get() {
    order += "R";
    return function (this: unknown, value: number) {
      order += this === Capability ? "T" : "X";
      return {
        then(accept: any, reject: any) {
          if (value) accept(value);
          reject(42);
          accept(0);
        },
      };
    };
  },
});
function* items() {
  order += "S";
  yield 7;
  yield 0;
}
const aggregate = P.allSettled.call(Capability, items());
console.log("capability", aggregate instanceof Capability, order);

let before = "";
try {
  const invalid = Promise.all(1 as any);
  before = "returned";
  await invalid;
} catch (error) {
  console.log("invalid input", before, error instanceof TypeError);
}

{
  const jobs: Promise<number>[] = [Promise.resolve(7)];
  const absent: Promise<number> = jobs[3]!;
  console.log("absent promise", await jobs[0], await absent, absent === undefined);
}

async function sum(value: number): Promise<number> {
  let total = 0;
  for (const item of [value]) total += await item;
  return total;
}
console.log("awaited item", await sum(2));

{
  const { promise, resolve, reject } = Promise.withResolvers<string>();
  const failing: PromiseWithResolvers<number> = Promise.withResolvers();
  const first = promise.then((value) => value + "!");
  resolve("first");
  reject(new Error("late"));
  failing.reject(new RangeError("failed"));
  console.log("resolvers", await first, await failing.promise.catch((error) => error instanceof RangeError));
}
