let checksum = 0;
for (let i = 0; i < 12; i++) {
  const object: any = {};
  const alias = object;
  for (let j = 0; j < 20; j++) {
    alias["field_" + j] = i * 20 + j;
  }
  checksum += object["field_0"] + object["field_" + 19];
}
console.log(checksum);

const numbers: any = {};
const alias = numbers;
console.log(alias["missing"] === undefined);
console.log(alias["first"] = 7, numbers.second = 11);
alias.length = 13;
numbers.size = 17;
numbers.groups = 19;
numbers.index = 23;
numbers.input = 29;
numbers["é\0雪"] = 31;
numbers[""] = 37;
console.log(numbers.first, alias.second, numbers.length, numbers.size);
console.log(numbers.groups, numbers.index, numbers.input, numbers["é\0雪"], numbers[""]);
console.log(JSON.stringify(numbers), Object.keys(numbers).length, Array.isArray(numbers));

const dependent: any = {};
dependent["total"] = numbers.first + numbers.second;
const array: any[] = [];
array.push(dependent["total"]);
console.log(JSON.stringify(array));

interface Row { value: number }
const parsed: Row = JSON.parse('{"value":7,"extra":{"keep":[1,"雪"]}}');
const rows: any[] = [];
const byKey: any = {};
rows.push(parsed);
byKey["row"] = parsed;
parsed.value = 9;
console.log(JSON.stringify(rows));
console.log(JSON.stringify(byKey));
const copied: Record<string, Row> = JSON.parse(JSON.stringify(byKey));
console.log(JSON.stringify(copied));
const keys = Object.keys(byKey);
byKey["late"] = parsed;
console.log(keys.length, Object.keys(byKey).length);

interface Item { count: number }
const items: Record<string, Item> = { first: { count: 1 } };
const dynamic: any = [items, [items]].flat()[1];
const shared: Item = { count: 2 };
dynamic["second"] = shared;
dynamic["first"] = dynamic["second"];
shared.count = 3;
console.log(JSON.stringify(items), items["first"] === items["second"], Object.keys(dynamic).join());
console.log(delete dynamic["first"], delete dynamic["absent"], "first" in items, Object.keys(items).length);
items["third"] = { count: 4 };
Object.freeze(dynamic);
for (const change of [() => { dynamic["new"] = shared; }, () => { dynamic["third"] = shared; }, () => { delete dynamic["third"]; }]) {
  try { change(); } catch (error) { console.log((error as Error).name, JSON.stringify(items)); }
}
const extended = (source: { count: number } | null, key: string) => {
  let result: Record<string, any> = {};
  if (source) result = { ...source };
  result[key] = 5;
  return result;
};
console.log(JSON.stringify(extended({ count: 6 }, "added")), JSON.stringify(extended(null, "added")));

export {};

{
  type Shape =
    | { kind: "circle"; radius: number; [key: string]: unknown }
    | { kind: "square"; width: number; [key: string]: unknown };
  const area = (shape: Shape) => (shape.kind === "circle" ? shape.radius * 3 : shape.width ** 2);
  const nodes: { first: { n: number }; [key: string]: { n: number } } = { first: { n: 1 } };
  nodes.last = nodes.first;
  nodes[["fi", "rst"].join("")].n++;
  const counts: { total: number; [key: string]: number | string } = { total: 1 };
  (counts as any).done = true;
  console.log("named-dictionaries", area({ kind: "circle", radius: 2 }), area({ kind: "square", width: 3, id: 1 }),
    nodes.last.n, JSON.stringify(nodes), counts.done, counts.total + 1);
}

{
  const stock = (): Record<string, number> => ({ tea: 3 });
  const mark = Symbol("mark");
  const attempt = (change: (items: Record<string, number>) => void) => {
    const items = stock();
    try { change(items); } catch (error) { console.log((error as Error).name); }
    try { items.milk = 1; } catch (error) { console.log((error as Error).name); }
    console.log("dictionary-properties", JSON.stringify(items), items.milk, Object.isExtensible(items), (items as any)[mark]);
  };
  attempt((items) => Object.freeze(items));
  attempt((items) => Object.defineProperty(items, "milk", { get: () => 7 }));
  attempt((items) => Object.setPrototypeOf(items, { milk: 5 }));
  attempt((items) => { (items as any)[mark] = 2; });
  attempt((items) => Reflect.set(items, "milk", 9));
}
