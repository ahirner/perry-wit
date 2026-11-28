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
