class Row {
  label: any = 1
}
function yields(...values: any[]) {
  return function (this: any) {
    this.label = "read"
    return values.values()
  }
}
const items: any = [{ n: 1 }]
items[Symbol.iterator] = () => [7, 8].values()
for (const item of items) console.log(item)
const [first, second = 3, third = 4] = items
console.log(first, second, third)
const [head, ...rest] = items
console.log(head, rest.length, rest[0])

const row: any = new Row()
row[Symbol.iterator] = yields("a", "b")
for (const item of row) console.log(item)
console.log(row.label + 1)

const plain: any = { label: 1 }
plain[Symbol.iterator] = yields({ n: 5 })
const [{ n }] = plain
console.log(n, plain.label + 1)

const child: any = { label: 1 }
Object.setPrototypeOf(child, plain)
const [] = child
console.log(child.label + 1)

const shared: any = { value: 1 }
const pair: any = [0]
pair[Symbol.iterator] = () => [shared, shared].values()
const [, alias] = pair
alias.value = { deep: 2 }
console.log(shared.value.deep)

{
  const named: [number, string] = [1, "a"], marked: [number, string] = [2, "b"], linked: [number, string] = [3, "c"], assigned: [number, string] = [4, "d"];
  Object.defineProperty(named, "label", { value: "first", enumerable: true });
  Object.defineProperty(marked, Symbol("mark"), { value: 0 });
  Object.setPrototypeOf(linked, { inherited: 0 });
  Object.assign(assigned, { extra: 0 });
  console.log("tuple-properties", Object.keys(named).join(), named[0], marked[0], linked[0], Object.keys(assigned).join(), assigned[0]);
}

{
  const held: any = {};
  const log: any[] = [];
  function* source(): any {
    try { for (let n = 5; ; n++) { log.push(n); yield n; } } finally { log.push("closed"); }
  }
  function* nested(): any {
    const all = [[held[yield "a"]], , held[yield "b"] = 9, ...held[yield "c"]] = [[1], 2, undefined, 3, 4];
    return all.length;
  }
  function* lazy(): any {
    [held[yield "x"], held[yield "y"]] = source();
    return "done";
  }
  const run = (steps: any, keys: string[]) => {
    log.push(steps.next().value);
    for (const key of keys) log.push(steps.next(key).value);
    return steps;
  };
  run(nested(), ["one", "two", "rest"]);
  run(lazy(), ["p", "q"]);
  log.push(run(lazy(), ["r"]).return("left").value);
  try { run(lazy(), ["s"]).throw(new Error("thrown")); } catch (error: any) { log.push(error.message); }
  console.log("suspended-targets", JSON.stringify(log), JSON.stringify(held));
}
