function power(count: number, value: number): number {
  while (count > 0) {
    value = value * 3
    count--
  }
  return value
}
function scale(value: number): number {
  return value * 4294967296
}
const wide = parseInt("9007199254740992")
const low = [1, 2].map((n) => scale(scale(n | 0)))
console.log(power(41, 1), 6 & 3)
console.log(low.join(), scale(scale(5 & 7)), Math.max(scale(3 | 0), 1))
console.log(wide * 4096, wide * -4096, wide * wide, -wide - wide * 1024)

{
  const mark = Symbol("mark");
  const names: any[] = [mark, "a", 1];
  const stock: Record<string, number> = { a: 1, 1: 5 }, counts: Record<string, number> = { a: 1 };
  const found = names.map((name) => stock[name]);
  delete stock[names[0]];
  for (const name of names) counts[name] = (counts[name] ?? 0) + 1;
  console.log("symbol-names", found.join(), Object.keys(stock).join(), JSON.stringify(counts), (counts as any)[mark]);
}
