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
