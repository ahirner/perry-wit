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
