const release = Symbol.dispose || Symbol.for("dispose");

class Counter {
  count = 0;
  dispose() { throw new Error("called the string-keyed method"); }
  [Symbol.dispose]() { this.count++; }
}

function shadow(release: number) {
  const Symbol = { dispose: release };
  const choices = [() => 7, () => 8];
  return choices[release]() + choices[Symbol.dispose]();
}

const direct = new Counter();
const aliased = new Counter();
direct[Symbol.dispose]();
aliased[release as typeof Symbol.dispose]();
if (shadow(1) !== 16) throw new Error("wrong shadowed key");
console.log(direct.count, aliased.count);

let order = "";
class Entry {
  label: string;
  constructor(label: string) { this.label = label; }
  [Symbol.dispose]() { order += this.label; }
}

function scoped(exit: number) {
  using absent = null, missing = undefined;
  using outer = new Entry("a");
  using inner = new Entry("b");
  if (exit === 1) return;
  if (exit === 2) throw new Error("body");
  order += ".";
}
for (let exit = 0; exit < 3; exit++) {
  try { scoped(exit); } catch (error) { order += "c"; }
}
console.log(order);

function fail(): Entry { throw new Error("acquire"); }
try {
  using acquired = new Entry("x"), missing = fail();
} catch (error) { order += "c"; }
console.log(order);

class Failing {
  [Symbol.dispose]() { throw "dispose"; }
}
try {
  using entry = new Failing();
  throw "body";
} catch (error) {
  if (!(error instanceof SuppressedError)) throw error;
  console.log(error.name, error.error === "dispose", error.suppressed === "body");
}

const failure = new SuppressedError(() => 41, () => 1, "both");
const handlers: any = Object.create(null);
handlers.primary = failure.error;
handlers.secondary = failure.suppressed;
console.log(handlers.primary() + handlers.secondary());
