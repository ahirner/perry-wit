const five = { get: () => 5, enumerable: true };
{
  const collect = (...items: number[]) => items;
  const first = (...items: number[]) => { Object.defineProperty(items, 0, five); return items[0]; };
  const words = "a,b".split(","), matches = "ab".match(/[ab]/g)!, rest = collect(1, 2);
  const nested = structuredClone({ list: [1, 2] }).list, held = { keys: Object.keys({ a: 1, b: 2 }) };
  Object.defineProperty(words, 0, five);
  Object.defineProperty(matches, 0, five);
  Object.defineProperty(rest, 0, five);
  Object.defineProperty(nested, 0, five);
  Object.defineProperty(held.keys, 0, five);
  console.log("created", words[0], matches[0], rest[0], nested[0], held.keys[0], first(1, 2), words.length);
}
{
  const converted = [1, 2];
  const converter: any = { valueOf() { Object.defineProperty(converted, 0, five); return 1; } };
  console.log("converted", converter + 1, converted[0]);
}
{
  const [, ...rest] = [1, 2, 3];
  Object.defineProperty(rest, 0, five);
  console.log("destructured", rest[0], rest.length, JSON.stringify(rest));
}
{
  const change = (items: any, index: number) => { Object.defineProperty(items, index, five); };
  const [entry] = new Map([["a", 1]]), pair = ["b"].entries().next().value!;
  change(entry, 0);
  change(pair, 1);
  console.log("iterated", entry[0], entry[1], pair[0], pair[1]);
}

export {};
