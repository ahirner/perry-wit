export {};

{
  const map = new Map([[1, 2]]);
  const letters = new Set(["a", "b"]);
  const items = [1, 2].values();
  (map as any)[Symbol.iterator] = function* () { yield 9; };
  Object.defineProperty(letters, Symbol.iterator, { value: () => ["c"].values() });
  (items as any)[Symbol.iterator] = () => ["d"].values();
  const seen: string[] = [];
  for (const entry of map) seen.push(String(entry));
  console.log("installed-iterators", seen.join(), Array.from(letters).join(), [...items].join(), [...new Map([[3, 4]])].join());
}

{
  const date = new Date(0);
  const set = new Set([1]);
  (date as any).then = (resolve: (value: number) => void) => resolve(6);
  Object.defineProperty(set, "then", { value: (_: unknown, reject: (reason: string) => void) => reject("no") });
  const reason = await Promise.resolve(set).then(() => "set", (reason) => reason);
  console.log("installed-then", String(await date), reason, String(await new Date(1) instanceof Date));
}

{
  class Plain { n = 1; }
  class Field { toString = () => "field"; }
  class Tree { child: Tree | null = null; toString(): string { return this.child ? `(${this.child})` : "leaf"; } }
  const tree = new Tree();
  tree.child = new Tree();
  const absent = `${tree.child.child}`;
  const plain = new Plain();
  const before = String(plain);
  (plain as any).toString = () => "installed";
  console.log("class-text", absent, String(tree), before, String(plain), `${new Field()}`);
}

{
  const pair: [number, string] = [1, "a"], sparse: [number, string] = [2, "b"];
  const table: Record<string, number> = { a: 1 };
  try { throw pair; } catch (failure: any) { failure.label = "x"; }
  try { throw sparse; } catch (failure: any) { delete failure[0]; }
  try { throw table; } catch (failure: any) { Object.defineProperty(failure, "b", { value: 2 }); }
  console.log("thrown-aggregates", Object.keys(pair).join(), pair[1], 0 in sparse, sparse.length, table.b, Object.keys(table).join());
}

{
  function* numbers() { yield 3; }
  const first = (value: object): any => {
    try { throw value; } catch (failure: any) { for (const item of failure) return item; }
  };
  const held: any = { list: [1].values(), map: new Map([[2, 4]]).keys(), set: new Set([5]).values() };
  const items = Object.keys(held).map((name) => { const [item] = held[name]; return item; });
  console.log("held-iterators", first(numbers()), first(new Set([4])), first([6].values()), items.join());
}

{
  const log: string[] = [];
  function* count(): Generator<number> {
    try { for (let i = 0; ; i++) yield i; } finally { log.push("closed"); }
  }
  const total = [1, 2, 3].values().map((n) => n * 2).toArray().reduce((sum, n) => sum + n, 0);
  const odd = count().filter((n) => n % 2 === 1).drop(1).take(2);
  const pairs = new Map([["a", 1]]).entries().flatMap(([key, value]) => [key, value]);
  console.log("iterator-helpers", total, [...odd].join(), [...pairs].join(), count().find((n) => n > 4), log.length);
  log.length = 0;

  class Steps extends Iterator<number> {
    n = 0;
    end: string;
    constructor(end: string) { super(); this.end = end; }
    next(): IteratorResult<number> { return { done: false, value: this.n++ }; }
    return(): IteratorResult<number> { log.push("return"); if (this.end) throw new Error(this.end); return { done: true, value: undefined }; }
  }
  const attempt = (run: () => unknown) => {
    let end = "none";
    try { run(); } catch (error) { end = String(error); }
    log.push(end);
  };
  attempt(() => new Steps("close").map((n) => n).return!());
  attempt(() => new Steps("close").forEach(() => { throw new Error("callback"); }));
  attempt(() => new Steps("").take(-1));
  attempt(() => new Steps("").flatMap(() => 1 as any).next());
  attempt(() => new Steps("").some(1 as any));
  attempt(() => Reflect.construct(Iterator, []));
  attempt(() => [].values().reduce((a) => a));
  const running: any = count().map(() => running.next());
  attempt(() => { try { running.next(); } catch (error) { throw (error as Error).name; } });
  console.log("iterator-closing", log.join());

  const method: string = JSON.parse('"every"');
  const plain = Iterator.from({ n: 0, next() { return { done: this.n > 1, value: this.n++ }; } } as Iterator<number>);
  console.log("iterator-from", plain instanceof Iterator, plain.toArray().join(), Iterator.from("né").toArray().join(),
    (Iterator as any).concat([1], new Set([2])).toArray().join(), ([1, 2].values() as any)[method]((n: number) => n > 0));
}
