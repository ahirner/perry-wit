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
