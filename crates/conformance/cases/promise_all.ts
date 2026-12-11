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
