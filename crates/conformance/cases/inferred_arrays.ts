export {};

const items: any[] = [];
const alias = items;
const secondAlias: any[] = alias;
for (let i = 0; i < 8; i++) {
  items.push({
    id: i,
    name: "item_" + i,
    value: i * 3.14159,
    tags: ["tag_" + (i % 10), "tag_" + (i % 5)],
    nested: { x: i, y: i * 2 }
  });
  if (i % 2 === 0) {
    alias[i] = { id: i, name: "even", value: i, tags: ["a", "b"], nested: { x: i, y: i } };
  } else {
    secondAlias[i] = { id: i, name: "odd", value: i, tags: ["c", "d"], nested: { x: i, y: i } };
  }
}
const blob = JSON.stringify(items);
console.log(blob);
console.log(JSON.stringify(JSON.parse(blob)));

function count(n: number): number {
  const words = [];
  words.push("seed");
  const alias = words;
  for (let i = 0; i < n; i++) alias.push("first", "second");
  words[0] = "replacement";
  console.log(JSON.stringify(alias));
  return words.length;
}
console.log(count(3), count(1));

let label: "seed" | "next" = items.length > 0 ? "seed" : "next";
const labels: any[] = [];
labels.push(label);
labels.push("tail");
console.log(JSON.stringify(labels), labels[0].length);

class Counter {
  count(): number {
    const numbers: any[] = [];
    let i = 0;
    do { numbers.push(i); i++; } while (i < 2);
    while (i < 4) { numbers[i] = i; i++; }
    switch (i) {
      case 4: numbers.push(4); break;
      default: numbers.push(5);
    }
    try { numbers.push(6); throw 1; } catch { numbers.push(7); } finally { numbers.push(8); }
    console.log(JSON.stringify(numbers));
    console.log(numbers[20] === undefined, numbers[20] + 1);
    return numbers.length;
  }
}
console.log(new Counter().count());

interface Row { value: number }
function buildMixed(n: number): any[] {
  const values: any[] = [];
  for (let i = 0; i < n; i++) values.push(i);
  values[1] = 'snow 雪';
  values[2] = { value: 7 };
  return values;
}
const values = buildMixed(6);
values[0] = values[0] + 1;
values[1] = values[1] + 1;
console.log(JSON.stringify(values));
console.log(values[0], values[1], values[2].value, values[0].value);
console.log(values[99] === undefined, values[99] + 1, values[1] !== '', values[2] === values[2]);
const row: Row = JSON.parse('{"value":4,"extra":{"keep":[1,"雪"]}}');
const boxed: (number | string | Row)[] = [1, 'x', row];
console.log(JSON.stringify(boxed));
const copied: (number | string | Row)[] = JSON.parse(JSON.stringify(boxed));
console.log(JSON.stringify(copied));
const graph: unknown = JSON.parse('[1,"雪",{"value":3,"extra":true}]');
const decoded: (number | string | Row)[] = graph as (number | string | Row)[];
console.log(JSON.stringify(decoded));

// Without function values, a dynamic array converts through the built-in toString: a nested
// array joins with commas, a cycle joins to the empty string, an error is its name and message,
// and a symbol raises.
{
  const nested: any = JSON.parse("[1,[2,[3,null]],[]]");
  nested.push(nested);
  const errors: any = [new RangeError("r"), new Error("")];
  let deep: any = JSON.parse("[7]");
  for (let i = 0; i < 100; i++) deep = [deep];
  const symbols: any = [Symbol("s")];
  let symbolText = "";
  try {
    symbolText = String(symbols);
  } catch (e: any) {
    symbolText = e.name;
  }
  console.log("builtin-join", String(nested), nested.join("-"), `${errors}`, String(deep), symbolText,
    Number(JSON.parse("[[5]]")));
}
{
  // A bare `any[]` holds what code writes into it later, as `unknown[]` does.
  const cell: any[] = [undefined];
  cell[0] = { ready: true };
  cell.push("text");
  console.log("any-array-writes", JSON.stringify(cell), typeof cell[0]);
}
{
  const declared: string[] = ["a"];
  const keys = Object.keys({ k: 1 }), list = ["x"], held = ["y"];
  const hold: any = { held };
  const show = (values: string[]) => values.join("-");
  console.log("shared-helper", declared.join("-"), keys.join("-"), list.join("-"), held.join("-"), show(declared), show(keys));
  keys.push(Symbol.for("s") as any);
  (function widen() { (list as any).push(5); })();
  (function widen(holder: any) { holder.held.push(6); })(hold);
  console.log("widened-helper", keys.length, typeof keys[1], list.join("-"), held.join("-"), declared.join("-"), show(declared));
}
{
  const kept = { list: [1] };
  const keep = (values: any) => { kept.list = values; };
  const flags = [5], words = [7];
  keep(flags); keep(words);
  (flags as any)[1] = true; (words as any)[1] = "s";
  console.log("diverging-arguments", JSON.stringify(kept.list), JSON.stringify(flags), (kept.list as any) === words);
}
{
  const rows: { key: string }[] = [{ key: "b" }];
  const index = (items: { key: string }[]) => new Map(items.map(row => [row.key, row] as const));
  const table = index(rows), partial = index(rows);
  table.set("y", rows[0]); partial.set("z", rows[5]);
  const ordered: { key: string }[] = [...table.values()].toSorted((a, b) => a.key < b.key ? -1 : 1);
  const pick = (first: boolean) => first ? table : partial;
  console.log("collection-versions", ordered.length, ordered[0] === rows[0], pick(true) === table,
    [...pick(false).values()].map(row => row?.key ?? "none").join());
}
{
  const scaled = (next: (x: number) => number[], k: number) => (x: number) => next(x * k);
  const list = scaled(scaled(x => [x], 2), 3)(1);
  list.push(parseInt("4503599627370497"));
  console.log("unreached-dispatch", list.join());
}
{
  type Count = { n: number };
  const rows: Count[] = [{ n: 1 }, { n: 2 }], groups = new Map<string, Count[]>(), last = new Map<string, Count>();
  const hold: any = { rows, groups, last };
  const assign = (target: any, key: string, value: unknown) => { target[key] = value; };
  assign(hold, ["no", "te"].join(""), "none");
  const copy = rows.slice();
  groups.set("all", copy).set("some", rows.filter(row => row.n > 1));
  copy.push({ n: 3 });
  const all = groups.get("all")!, spread = [...all];
  groups.set("twice", [...all, ...spread]);
  last.set("size", { n: groups.size });
  last.set("copy", { ...last.get("size")! });
  console.log("stored-layouts", all === copy, [...groups.values()].map(group => group.length).join(), last.get("copy")!.n);
  hold.last.set = (key: string) => { hold.note = key; };
  last.set("ignored", { n: 0 });
  console.log("replaced-store", hold.note, last.size, last.get("ignored")?.n);
}
{
  const wrap = (value: any, depth: number): any => depth === 0 ? value : wrap({ inner: value }, depth - 1);
  const pack = (value: any, depth: number): any => depth === 0 ? value : pack([value], depth - 1);
  const flip = (value: any, depth: number): any => depth === 0 ? value : flip(depth % 2 ? [value] : { inner: value }, depth - 1);
  console.log("nested-arguments", JSON.stringify([wrap([1], 3), pack({ a: 1 }, 3), flip({ a: 1 }, 5)]));
  const first = new Map<string, any>(), second = new Map<string, any>();
  first.set("k", 1);
  second.set("k", 2);
  first.set("s", "text");
  const [only] = new Set<(x: number) => number>([x => x + 1]);
  console.log("separate-collections", first.get("k"), second.get("k"), first.get("s"), second.size, only!(3));
}
{
  type Keyed = { key: string };
  const flag = Number("1") === 1;
  const rows = new Map<string, Keyed>(), partial = new Map<string, Keyed | undefined>();
  const names = new Set<string>(["a"]), nullable = new Set<string | null>();
  (flag ? rows : partial).set("gone", undefined);
  (flag ? names : nullable).add(null);
  const read = (table: Map<string, Keyed>) => { for (const row of table.values()) return row.key; return "none"; };
  let outcome = "";
  try { outcome = read(rows); } catch (error) { outcome = (error as Error).name; }
  let entries = new Map([["a", 1]]).entries();
  const absent = new Map<string, number | undefined>([["b", undefined]]);
  if (flag) entries = absent.entries() as any;
  for (const [key, value] of entries) console.log("shared-iterators", key, value === undefined);
  console.log("shared-collections", outcome, [...names].map(name => name === null).join(), nullable.size);
}
{
  const groups = new Map([["x", ["a"]]]), second = ["b"];
  groups.set("y", second);
  (second as any).push(1);
  const kept = { list: [[1]] };
  const keep = (values: any) => { kept.list = values; };
  const numbers = [[5]], words = [[7]];
  keep(numbers); keep(words);
  (numbers as any)[0][1] = true; (words as any)[0][1] = "s";
  console.log("inferred-entries", [...groups.values()].map(group => group.map(item => typeof item).join()).join("|"),
    groups.get("y") === second, JSON.stringify(kept.list), JSON.stringify(numbers));
}
{
  type Pair = [number, string];
  const shorten = (pair: Pair) => { pair.pop(); return pair; };
  const whole: Pair = [1, "a"], alias = whole, rows: Pair[] = [[2, "b"], whole], holder: { pair: Pair } = { pair: [3, "c"] };
  const same = shorten(whole) === alias;
  rows[0]!.reverse(); holder.pair.push("d" as never);
  const loose: (number | string)[] = holder.pair;
  loose[0] = "z";
  const entries = Object.entries({ k: 1 });
  entries[0]!.push("tail" as never);
  console.log("stored-tuples", same, JSON.stringify(rows), alias.length, JSON.stringify(holder), loose === holder.pair, JSON.stringify(entries));
}

{
  const pair: [number, string] = [1, "a"];
  const reasonOf = (promise: unknown): Promise<any> => (promise as any).then(null, (reason: any) => reason);
  const reason = await reasonOf(Promise.reject(pair));
  reason[0] = 5;
  const [settled] = await Promise.allSettled([Promise.reject(pair)]);
  if (settled.status === "rejected") settled.reason.label = "x";
  console.log("observed-throws", Array.isArray(reason), reason === pair, pair[0], Object.keys(pair).join());
}
