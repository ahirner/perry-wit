// Number formatting, radix conversion, Math, bigint and Uint8Array element conversion.

for (const value of [-0, NaN, Infinity, -Infinity, 1e-7, 1e-6, 1e20, 1e21]) {
  console.log("coercion", value, String(value), "" + value, `${value}`);
}
console.log("radix", (255).toString(16), (-10).toString(2), (18446744073709551616).toString(16), (0.1).toString(3));
console.log("radix-tiny", (1e-20).toString(2));

const b1: bigint = 100n;
const b2: bigint = 35n;
console.log("bigint", String(b1 - b2), String(b1 + b2), String(b1 * 2n), String(b1 / b2), String(b1 % b2), b1 > b2, b2 < b1);

const integers = [7n];
for (const value of [integers[0], integers[1]]) {
  console.log("numeric", String(value + value), String(-value), String(~value));
}
try {
  console.log(integers[1] + (console.log("right operand"), 1n));
} catch (error) {
  console.log("mixed operands", error instanceof TypeError);
}
const names = ["x"];
console.log("add", names[0] + 1, typeof (names[1] + 1), names[1] + 1);

for (const x of [0, 1, -0.5, 2.5, -2.5, 7, NaN]) {
  console.log("math", `${x} ${Math.floor(x)} ${Math.ceil(x)} ${Math.trunc(x)} ${Math.abs(x)} ${Math.round(x)} ${Math.min(x, 3)} ${Math.max(x, -1)}`);
  const bytes = new Uint8Array([x, 256 + x, -1, 1.7]);
  const sub = bytes.subarray(1, 3);
  sub[0] = 300;
  const copy = new Uint8Array(bytes);
  copy.set(sub, 2);
  let joined = "";
  for (let i = 0; i < copy.length; i++) joined += `${copy[i]},`;
  console.log("bytes", joined, bytes[9] === undefined, sub.byteLength, copy.join("-"), `${copy}`, copy + "");
}
const view = new Uint8Array(2);
const input = { valueOf() { console.log("coerce byte"); return 258; } };
console.log((view["0"] = input as any) === input, view[0]++, view[0],
  view[1] = "257" as any, view[1], view[1] = undefined as any, view[1]);
try { view[0] = 1n as any; } catch (error) { console.log(error instanceof TypeError, view[0]); }
const words = new Int32Array(2);
words[0] = 2147483648;
words[1] = -4294967297;
words[2] = 1;
console.log("signed words", words.length, words[0], words[1], words[2], Object.keys(words).join(","));
const wordSource: any = JSON.parse('[1,"4294967295",-3.5]');
const copiedWords = new Int32Array(wordSource);
wordSource[0] = 9;
console.log("copied words", copiedWords.length, copiedWords[0], copiedWords[1], copiedWords[2]);
const boxedWords: any = copiedWords;
const wordIterator = boxedWords[Symbol.iterator]();
console.log("word iterator", boxedWords.values === new Uint8Array()[Symbol.iterator], wordIterator.next().value,
  Array.from(copiedWords).join(","), [...copiedWords].join(","));
copiedWords[1] = -9;
console.log("live word iterator", wordIterator.next().value, Array.from(boxedWords, (value: number, index) => value + index).join(","));
console.log("remaining words", [...wordIterator].join(","), [...copiedWords.keys()].join(","));
const wordWindow = copiedWords.subarray(1);
const snapshot = wordWindow.slice();
wordWindow.fill(-66000, 0, 1);
copiedWords.set(copiedWords.subarray(0, 2), 1);
console.log("word views", snapshot.join(":"), copiedWords.join(":"), wordWindow.byteOffset,
  copiedWords.every((value, i, source) => source === copiedWords && value === source[i]));
copiedWords[0] = 0x01020304;
const overlappingBytes = new Uint8Array(copiedWords.buffer).subarray(0, 3);
copiedWords.set(overlappingBytes);
console.log("converted words", copiedWords.join(","));
Object.defineProperty(boxedWords, Symbol.iterator, { value() { return [-10].values(); } });
let iteratedWords = "";
for (const value of copiedWords) { iteratedWords += value; }
console.log("custom word iterator", iteratedWords, [...boxedWords].join(","), Array.from(boxedWords).join(","),
  Array.from(copiedWords, (value, index) => value + index).join(","));
console.log("transcendentals", Math.exp(0), Math.log1p(0), Math.cbrt(-8),
  Math.atan2(-0, -1), Math.pow(2, -3), Math.pow(-1, Infinity), 2 ** (2 ** 3));
function applyPair(f: (x: number, y: number) => number) { return f(3, 4); }
function parsedHypot(x: string, y: string) { return Math.hypot(+x, parseInt(y)); }
const variadicHypot: any = Math.hypot;
console.log("math-coercion", Math.E === Math.exp(1), Math.PI, (Math.abs as any)("-3"),
  variadicHypot.length, variadicHypot("3", 4), (Math.max as any)(), (Math.min as any)(undefined));
console.log("math-references", applyPair(Math.hypot), applyPair(Math.pow), Math.abs === Math["abs"]);
const math = Math;
const parse = JSON.parse;
const get = Reflect.get;
console.log("namespace identity", math === globalThis.Math, math.abs === Math.abs,
  parse === globalThis.JSON.parse, get === globalThis.Reflect.get, get(math, "PI") === Math.PI,
  Object.prototype.toString.call(Reflect), Object.isFrozen(math), Object.isFrozen(math.abs));
const operands: any = parse("[null,5]");
operands[0] = { valueOf() { operands[1] = 100; return 3; } };
console.log("argument snapshot", Math.max(...operands), operands[1]);
let mathOrder = "";
function argument(n: number) {
  mathOrder += "read" + n;
  return { valueOf() { mathOrder += "convert" + n; return n; } };
}
console.log("argument order", Math.pow(argument(2) as any, argument(3) as any), mathOrder);
console.log("math-hypot", parsedHypot("3", "4"));
const textBytes: any = JSON.parse("[]");
textBytes.push(new Uint8Array([0, 9, 10, 99, 100, 255]));
console.log("bytes-text", `${textBytes[0]}`, textBytes[0].join(undefined), textBytes[0].join(null),
  Array.prototype.toString.call(textBytes[0]), Uint8Array.prototype.toString === Array.prototype.toString);
const ByteView: any = Uint8Array;
try { ByteView(2); } catch (e: any) { console.log(e.name, e.message, new ByteView(2).length); }

function signedZero(value: number): string {
  return value === 0 && 1 / value < 0 ? "-0" : `${value}`;
}
console.log("rounded-zero", signedZero(Math.round(-0.25)), signedZero(Math.ceil(-0.5)), Math.trunc(-0.5));

function scalarStep(acc: number, i: number): number {
  return (acc + i * 3) % 1000003;
}

function scalarLoops(x: number): number {
  let acc = 0;
  for (let i = 0; i < x; i++) {
  acc = scalarStep(acc, i);
  }
  let k = 0;
  while (true) {
  k++;
  if (k > 10) { break; }
  if (k % 2 === 0) { continue; }
  acc = acc - 1;
  }
  return acc;
}
for (const x of [0, 1, 10, 1000, 7.5]) console.log("scalar-loops", x, scalarLoops(x));

let exactInteger = 1n;
for(let i=0;i<80;i++) exactInteger += exactInteger;
console.log("bigint-arithmetic", String(exactInteger + 1n), String(exactInteger - 1n), String(1n - exactInteger));

const numberFunction = globalThis.Number;
const stringFunction = globalThis.String;
console.log(numberFunction === Number, numberFunction(), numberFunction(undefined), numberFunction("42"));
console.log(stringFunction === String, stringFunction(42), stringFunction(), stringFunction(undefined));
// The global object holds the built-in functions under their names; a key names one or a
// property of the program's own.
globalThis.Number;
const fiberKey = "~fiber";
(globalThis as any)[fiberKey] = { context: 7 };
console.log("global-object", "parseInt" in globalThis, "PromiseWithResolvers" in globalThis, (globalThis as any)["parseFloat"]("2.5"),
  (globalThis as any)["parseInt"] === Number.parseInt, (globalThis as any)[fiberKey].context,
  new Date(0) instanceof globalThis.Date, (globalThis as any)["~missing"]?.context);

declare const optionalFeature: unknown;
const featureType = () => typeof optionalFeature;
console.log("missing-global", featureType());
(globalThis as any).optionalFeature = 7;
console.log("installed-global", featureType());

for (const x of [0, -0, 2.5, -2.5, 1.005, -0.0001, 999.995, 1e21, NaN, -Infinity]) {
  console.log("to-fixed", x.toFixed(), x.toFixed(2), x.toFixed(20));
}
for (const digits of [0.9, NaN, 100, 101, -1]) {
  try { console.log("to-fixed-digits", (1 / 3).toFixed(digits).length); }
  catch (error) { console.log("to-fixed-digits", error instanceof RangeError); }
}
{
  // Dynamic numbers and bigints call the methods of their prototypes.
  const holder: any = JSON.parse('{"n":1.5}');
  holder.big = 255n;
  holder.wide = -(2n ** 70n + 12345n);
  const n: any = holder.n;
  const big: any = holder.big;
  const wide: any = holder.wide;
  console.log("dynamic-bigint-equality", wide === BigInt(String(wide)), wide === -wide, wide === -12345n);
  const key: string = ["toFixed", "x"][Number(n === 0)];
  const typed = (x: any): string => typeof x === "bigint" ? (x * 2n).toString(16) : "number";
  console.log("dynamic-number", n.toFixed(2), n[key](1), n.toString(2), n.toString(), big.toString(16), big.toString(),
    typed(big), typed(n), Number.prototype.toString.call(7, 36), wide.toString(36), wide.toString(2), String(wide));
  for (const radix of [1, 37, NaN, 36.9]) {
    try { console.log("radix-range", (35).toString(radix), big.toString(radix)); }
    catch (error) { console.log("radix-range", (error as Error).name, (error as Error).message); }
  }
  try { Number.prototype.toFixed.call(holder, 1); }
  catch (error) { console.log("number-receiver", (error as Error).name, (error as Error).message); }
}

console.log("number-boolean", Number(true), Number(false), Number(true) + Number(false) * 2);
{
  let order = "";
  const value = {
    valueOf() { order += "v"; return 7; },
    toString() { order += "s"; return "17"; }
  };
  function* inputs() { yield value; order += "a"; yield 0; }
  const wrapped = new Number(...inputs());
  // @ts-expect-error Extra arguments run before Number converts its first operand.
  const n = Number(value, order += "b");
  // @ts-expect-error parseInt also evaluates arguments beyond its radix.
  const parsed = Number.parseInt(value as any, 10, order += "c");
  console.log("coercion-arguments", wrapped.valueOf(), n, parsed, order, parseInt === Number.parseInt);
}

// ToPrimitive calls valueOf and toString, guest methods included, in the order of the hint: string
// for String() and templates, number for arithmetic and ordering, default for `+`.
{
  const make = (text: string): any => JSON.parse(text);
  const single = make("[5]");
  const pair = make("[1,2]");
  const empty = make("{}");
  console.log("to-primitive-builtin", single + 1, pair + 1, empty + 1, single - 1, pair - 1, single * 2, empty * 2,
    Number(single), Number(pair), Number(empty), +single, single < 6, pair < 6, empty > 0);
  const error: any = new RangeError("bad");
  const nested = make("[1,[2,3],null]");
  console.log("to-primitive-string", error + "!", `${[single, pair]}`, String(nested), `${empty}`, String(error));
  const valued = make("{}");
  valued.valueOf = () => 42;
  const named = make("{}");
  named.toString = () => "7";
  const both = make("{}");
  both.valueOf = () => 1;
  both.toString = () => "two";
  console.log("to-primitive-guest", valued + 1, valued * 2, `${valued}`, valued + "", String(valued),
    named + 1, named * 2, Number(named), +named, `${named}`, both + 1, `${both}`, both + "", both > 0);
  const list = make("[1]");
  list.push(both);
  console.log("to-primitive-join", String(list), list + "", list.join("-"), JSON.stringify(list.map(String)),
    JSON.stringify(list.map(Number)));
  function optional(present: boolean) {
    const item = present ? { valueOf() { return {}; }, toString() { return "8"; } } : undefined;
    return Number(item);
  }
  const big = { valueOf() { return 2n; } };
  console.log("to-primitive-record", optional(true), optional(false), Number(big));
  try { console.log(+big); } catch (error) { console.log("unary-bigint", error instanceof TypeError); }
  const literal: any = { toString() { return "custom"; } };
  class Named { toString() { return "named"; } }
  const instance: any = new Named();
  console.log("to-primitive-literal", String(literal), `${literal}`, String(instance), `<${instance}>`);
  const failing = make("{}");
  failing.valueOf = () => { throw new RangeError("no value"); };
  const neither = make("{}");
  neither.valueOf = () => make("{}");
  neither.toString = () => make("[]");
  const bare: any = Object.create(null);
  for (const convert of [() => failing + 1, () => neither * 2, () => String(neither), () => String(bare)]) {
    try { console.log("to-primitive-error", convert()); } catch (error) {
      console.log("to-primitive-error", (error as Error).name, (error as Error).message);
    }
  }
  const getter = make("{}");
  Object.defineProperty(getter, "valueOf", { get() { return () => 9; } });
  const dates = make("[]");
  dates.push(new Date(0));
  console.log("to-primitive-getter", getter + 1, `${getter}`, Number(dates[0]), dates[0] * 1, dates[0] < 1);
}

function product(a: number, b: number) { return a * b; }
function relations(a: number, b: number) { return [a === b, a !== b, a < b, a <= b, a > b, a >= b].map(Number).join(""); }
function reciprocalSign(value: number) { return `${value}:${1 / value}`; }
for (const wide of [true, false]) {
  const parsed = parseInt(wide ? "9007199254740993" : "7");
  const rounded = parseFloat(wide ? "9007199254740992" : "0.5");
  const minimum = parseInt(wide ? "-9223372036854775808" : "-7");
  const maximum = parseInt(wide ? "18446744073709551615" : "6");
  const zero = parseFloat(wide ? "0" : "1.5");
  const mixed: (number | string)[] = [parsed, "x", 0.5, -zero, NaN];
  let sum = 0;
  for (let i = 0; i < 5; i++) sum += wide ? 3 * 2 ** 51 : 0.5;
  console.log("wide", parsed, parsed + 1, parsed * 2, parsed % 10, String(parsed), JSON.stringify([parsed, maximum]),
    maximum, maximum % 2, sum, sum + 1 === sum, product(maximum, 3), (maximum * maximum) | 0);
  console.log("wide-order", relations(parsed, rounded), relations(minimum, -(2 ** 63)), relations(maximum, 2 ** 64),
    relations(parsed, Infinity), relations(parsed, parseInt(wide ? "bad" : "1")));
  console.log("wide-math", Math.trunc(parsed), Math.abs(minimum), Math.max(parsed, rounded), Math.min(NaN, parsed),
    Math.hypot(parsed, 1), reciprocalSign(minimum % -1), reciprocalSign(Math.min(zero, -zero)), reciprocalSign(Math.max(-zero, zero)));
  console.log("wide-mixed", mixed.join(), mixed[0] === parsed, Object.is(mixed[3], -0), JSON.stringify(mixed));
}
console.log("wide-text", 9007199254740993, 18446744073709551615, (2 ** 53 + 1) % 2, parseInt("18446744073709551616"),
  parseInt("\u008510"), parseInt("7fffffffffffffff", 16).toString(36), (2 ** 53 + 2).toString(3), 1e300.toString(7), 0.9999999999999999.toString(3), Number("0x200000000000011"),
  JSON.stringify(JSON.parse("[9007199254740993,18446744073709551615,-9223372036854775809]")));
{
  const one = parseInt("1"), zero = parseInt("0");
  const flips = (start: number, count: number) => { let zero = start; for (let i = 0; i < count; i++) zero = zero * -1; return zero; };
  const chosen = (left: boolean, a: number, b: number) => left ? a : b;
  const least = (n: number) => Math.abs(n | 0);
  const clamp = (i: number, n: number) => Math.max(0, Math.min(i, n - 1));
  console.log("extremes", Math.max(5000000000, one | 0) | 0, Math.min(-5000000000, one | 0) >>> 0, least(-2147483648), least(-2147483648) | 0,
    clamp(9, 6), clamp(-4, 6));
  console.log("negative-zeros", 1 / Math.max(flips(0, one), -5 | 0), 1 / (flips(0, one) - (zero | 0)), 1 / (flips(0, 2) - (zero | 0)),
    1 / (chosen(true, 0, 5) * -1 - 0), 1 / (chosen(true, -4, 5) % 2 - (zero | 0)), 1 / Math.floor(chosen(true, 0, 5) * -1));
  let power = 1;
  for (let i = 0; i < 1100; i++) power = power * 2;
  const row = [7, 8, 9];
  row[power % 2] = 99;
  console.log("remainder-of-infinity", row[power % 2], row[0], row.length);
  console.log("limits", chosen(true, 9223372036854775808, 9223373136366403584) + chosen(true, -9223372036854775808, -5),
    (chosen(true, 10, 20) + chosen(false, -5, -10)) >>> 0);
  const count = (limit: number) => { let i = 0; while (i < (limit | 0)) i++; return i; };
  console.log("counted", count(5), count(-5), count(4294967290));
  const failures: string[] = [];
  const divisor: any = 0n, dividend: any = 1n, exponent: any = -1n;
  for (const run of [() => String(dividend / divisor), () => String(dividend % divisor), () => String(dividend ** exponent), () => JSON.stringify((1n & 255n) + 1n)]) {
    try { failures.push(run()); } catch (error) { failures.push((error as Error).name); }
  }
  console.log("bigint-failures", failures.join());
}
