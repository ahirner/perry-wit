export {};

const source = {
  [Symbol.asyncIterator]() { return this; },
  [Symbol.iterator]() { throw new Error("sync fallback"); },
  async next() { return { done: false, value: 42 }; },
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

function* values() {
  try { yield Promise.resolve(7); yield Promise.reject("rejected"); }
  finally { console.log("sync closed"); }
}
try {
  for await (const value of values()) console.log("sync value", value);
} catch (error) { console.log("sync rejection", error); }
