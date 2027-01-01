export {};
{
  type Rule = (value: string) => string;
  interface Hooks { before?: Rule; after: Rule | null }
  const run = (task?: () => number) => task ? task() : -1;
  const once = <T>(make: () => T) => () => make();
  const apply = <A, B>(step: (input: A) => B, input: A): B => step(input);
  const wrap = (text: string, hooks: Hooks) => {
    const before = hooks.before?.(text) ?? text;
    return hooks.after ? hooks.after(before) : before;
  };
  const loud: Rule = text => text.toUpperCase();
  const plain: Hooks = { after: null };
  const marked: Hooks = { before: text => text + "!", after: loud };
  console.log("function-slots", run(), run(() => 2), once(() => 1)() + 1, once(() => "x")(),
    apply((x: number) => x + 1, 4), apply(text => text + "b", "a"), wrap("a", plain), wrap("a", marked),
    marked.after === loud, plain.after === marked.after);
  Promise.resolve(() => 3).then(make => console.log("function-promise", make() + 1));
}

{
  type Callback = () => number;
  class Hooks {
    before?: Callback;
    after: Callback | undefined;
  }
  const bare = new Hooks();
  const set = new Hooks();
  set.before = () => 1;
  set.after = () => 2;
  const chosen = (given: boolean) => {
    let callback: Callback | undefined;
    if (given) callback = () => 3;
    return callback;
  };
  const listed = (given: boolean) => {
    let items: any;
    if (given) items = [1];
    return items;
  };
  console.log("function-unset", bare.before?.(), typeof bare.after, set.before() + set.after(), chosen(true)?.(), chosen(false)?.(), listed(true)?.length, listed(false)?.length);
}

{
  const double = (n: number) => n * 2;
  const caught = (raise: () => void): any => {
    try {
      raise();
    } catch (reason) {
      return reason;
    }
  };
  const thrown = caught(() => {
    throw double;
  });
  const refused = caught(() => structuredClone(double));
  console.log("function-boxed", typeof thrown, thrown(4), thrown === double, refused.name);
  Promise.reject(double).catch((reason) => console.log("function-rejected", reason(5)));
}

{
  class Dial { turns = 2; get position() { return 1; } }
  const dial = new Dial();
  let refused = false;
  try { (dial as any).position = 5; } catch (error) { refused = error instanceof TypeError; }
  console.log("getter-only", refused, dial.position, dial.turns);
}

{
  const parsed: any = JSON.parse('{"name":"ada","size":3,"on":true}');
  const text = (read: () => string) => read().length;
  const size = (read: () => number | null) => (read() ?? 0) + 1;
  const flag = (read: () => boolean) => (read() ? "on" : "off");
  const keep = <T>(items: T[], test: (item: T) => boolean): T[] => {
    const kept: T[] = [];
    for (let i = 0; i < items.length; i++) if (test(items[i])) kept.push(items[i]);
    return kept;
  };
  const each = <T, U>(items: T[], change: (item: T) => U): U[] => items.map(change);
  const tagged = (read: (item: { kind: "point"; x: number }) => string) => read({ kind: "point", x: 4 });
  const pair = (join: (...parts: number[]) => number) => join(5, 6);
  console.log("callback-contracts", text(() => parsed.name), size(() => parsed.size), size(() => null),
    flag(() => parsed.on), each(keep([1, 2, 3], (n: number) => n > 1), (n: number) => n * n).join(),
    tagged((item: { kind: string; x: number }) => item.kind + item.x), pair((a: number, b: number) => a * b));
}

{
  let text: any = "9";
  const before = text++;
  let when: any = new Date(4);
  when++;
  let wrapped: any = { valueOf: () => 6 };
  const step = () => --wrapped;
  let none: any = null;
  none++;
  console.log("updated-any", before, text, typeof text, when, step(), wrapped, none);
}

{
  class Pair {
    join(first?: any, second?: any, third?: any) { return [first, second, third].map(String).join() + arguments.length; }
    static size(first?: any, second?: any) { return arguments.length; }
  }
  const pair = new Pair(), two = [1, 2];
  const loose = pair as { join(...parts: unknown[]): string };
  console.log("spread-method", loose.join(...two, 9), loose.join(0, ...two), (Pair.size as (...parts: number[]) => number)(...two));
}

{
  function outer() {
    const tag = "T";
    function inner() {
      const point = { x: 1 };
      const unit = "px";
      class Base { size() { return point.x + unit; } }
      class Label extends Base {
        text: string;
        wrap = (text: string) => tag + text + unit;
        constructor(prefix: string) { super(); this.text = prefix + tag; }
        read() { return this.text + tag + ++point.x; }
      }
      return { Label };
    }
    return inner();
  }
  const { Label } = outer();
  const label = new Label("<");
  console.log("returned-class", label.read(), label.size(), new Label("[").read(), label.wrap("-"));
}

{
  function session() {
    let user: string | undefined = "ann";
    const seen: (string | number)[] = [1];
    const best: [number, { score: number } | null] = [1, null];
    class Base { note() { return () => { seen.push("two"); seen[0] = "one"; }; } }
    class Session extends Base {
      leave = () => { user = undefined; };
      constructor() { super(); best[1] = { score: 3 }; }
    }
    const session = new Session();
    session.leave();
    session.note()();
    return JSON.stringify([user ?? "none", seen, best]);
  }
  console.log("written-captures", session(), session());
}

{
  const classes: { new (): { read(): string } }[] = [];
  let writes = 0;
  for (let i = 0, last = [7]; i < 3; i++, last = [i]) {
    writes++;
    classes.push(
      class {
        read(): string {
          return `${i}:${last}:${writes}`;
        }
      },
    );
  }
  console.log("loop-class", classes.map((Class) => new Class().read()).join());
}

{
  function* steps(): Generator<() => string> {
    const label = (n: number) => `n${n}`;
    outer: for (let i = 0, first = () => i; i < 5; i++) {
      for (const skipped of [1, 3]) if (i === skipped) continue outer;
      yield () => `${label(i)}:${first()}`;
      if (i === 2) i++;
    }
    yield () => label(9);
  }
  console.log("loop-suspended", [...steps()].map((read) => read()).join());
}

{
  let late: (n: number) => number;
  let count: number;
  const read = () => [typeof late, late?.(1), count === undefined, typeof count].join();
  const before = read();
  late = (n) => n + 1;
  count = 2;
  console.log("unwritten", before, read());
}

{
  const reads: (() => unknown)[] = [];
  for (let turn = 0; turn < 2; turn++) {
    try {
      throw new RangeError(`turn ${turn}`);
    } catch (reason) {
      reads.push(() => (reason as Error).message);
    }
    try {
      throw turn;
    } catch (reason) {
      class Holder {
        held = reason;
      }
      reads.push(() => reason, () => new Holder().held);
      reason = turn ? null : [turn];
    }
  }
  console.log("caught-captures", JSON.stringify(reads.map((read) => read())));
}

{
  const items = [{ tag: "A" }, { tag: "B" }];
  const source: Iterable<{ tag: string }> = { [Symbol.iterator]: () => items[Symbol.iterator]() };
  const copied: { tag: string }[] = [];
  for (const item of source) copied.push(item);
  console.log("iterable-records", [...source, { tag: "C" }].map((item) => item.tag).join(), copied[0] === items[0]);
}

{
  const rows = [{ a: 1 }, { b: "x" }];
  const count = (row: any) => { row.count = 2; };
  rows.forEach(count);
  console.log("added-members", JSON.stringify(rows));
}

{
  function same(text: string) { return text; }
  function read(key: string, find: ((key: string) => string) | null = null, after: (text: string) => string = same) {
    return after(find === null ? key : find(key));
  }
  console.log("default-callbacks", read("a"), read("b", null), read("c", (key) => key + key), read("d", null, (text) => text + "!"));
}

{
  function pick(n: number) {
    switch (n) {
      case shared().length: return "shared";
      case 1: return shared() + [...steps()].join();
      default: function shared() { return "late"; } function* steps() { yield 1; yield 2; }
    }
    return "none";
  }
  function shared() { return "outer"; }
  { function shared() { return "inner"; } console.log("block-functions", pick(1), pick(4), shared.name, shared()); }
}

{
  const outcome = (make: () => unknown) => {
    try {
      make();
      return "accepted";
    } catch (error) {
      return (error as Error).name;
    }
  };
  console.log("function-text", outcome(() => Function("if (1) function f() {}")), outcome(() => Function("a: b: function f() {}")),
    outcome(() => Function("a: let x;")), outcome(() => Function("while (0) function f() {}")),
    outcome(() => Function("'use strict'; if (1) function f() {}")), outcome(() => Function("if (1) a: function f() {}")));
}
