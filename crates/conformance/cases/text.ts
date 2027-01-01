// String operations, UTF-16 code units, regex search and scalar iteration.

function present(value: string | undefined): number {
  return !value ? 0 : value.length;
}
function splitHeader(header: { value: string }): string[] {
  return header.value.split(",");
}
function headers(n: number): string {
  const parts = splitHeader({ value: ",max-age=1,private," });
  const characters = "é漢".split("");
  const blank = "".split("");
  const whole = "".split(",");
  let result = present(parts[0]) + present(parts[1]) + present(parts[8]);
  if (!n) result += 100;
  const parsed = JSON.parse('[false,true,0,1,"","x",null,[],{}]');
  for (let i = 0; i < 9; i++) {
    if (parsed[i]) result += 1;
  }
  return `${result}:${parts.length}:${characters.length}:${blank.length}:${whole.length}`;
}
for (const n of [0, -0, NaN, 1, -1, Infinity]) console.log("header", headers(n));

function charLoop(s: string): number {
  let count = 0;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "-") count++;
  }
  return count;
}
const words = "  hello,  world;foo\tbar  ".trim().split(/[,;\s]+/);
const nums: number[] = [1, 2, 3];
const empty: string[] = [];
const optional: Array<string | null | undefined> = ["a", null, undefined, "b"];
console.log("join", words.join("-"), words.join(""), words.join(), nums.join(":"), empty.join(","), optional.join("-"));
console.log("replace", "a-b-c".replace("-", "_"), "a-b-c".replaceAll("-", "_"), "ab".replaceAll("", "-"));
console.log("replace-regex", "hello   world\tfoo".replace(/\s+/, " "), "hello   world\tfoo".replace(/\s+/g, " "), "hello   world\tfoo".replaceAll(/\s+/g, "_"));
try { "a".replaceAll(/a/, "b"); }
catch (error) { console.log("replaceAll-nonglobal", error instanceof Error && error.name); }
function captureLayout(pattern: RegExp) {
  return "a".replace(pattern, (...args) => args.map(value => String(value)).join("|"));
}
console.log("replace-captures", captureLayout(/a/), captureLayout(/(a)/));
{
  const input = "a".repeat(65536);
  const pattern = /(.+)/g;
  pattern.lastIndex = 7;
  try { input.replace(pattern, "$1".repeat(65536)); }
  catch (error) { console.log("replace-overflow", error instanceof RangeError, pattern.lastIndex); }
  try { input.replaceAll("a", "$'"); }
  catch (error) { console.log("replace-suffix", error instanceof RangeError); }
  const mixed = input.slice(1) + "é";
  try { mixed.replace(mixed, "$&".repeat(8192)); }
  catch (error) { console.log("replace-units", error instanceof RangeError); }
  console.log("replace-fit", input.replace(/a+/g, "$$".repeat(65536)).length);
}

console.log("replace-patterns", "abc".replace(/b/, "[$&:$`:$':$$]"), "ab".replace(/(?:)/g, "-"), "Hello HELLO hello".replace(/hello/gi, "hi"));
console.log("split-regex", JSON.stringify("ab".split(/(?:)/)), JSON.stringify("ab".split(/^/)), JSON.stringify("ab".split(/$/)), JSON.stringify("ab".split(/b$/)), JSON.stringify("".split(/$/)));
console.log("trim-pad", "  hi  ".trimStart(), "  hi  ".trimEnd(), "5".padStart(3, "0"), "5".padEnd(3, "0"), "abc".padStart(6, "xy"), "abc".padEnd(6, "xy"));
console.log("at", "é漢z".at(0), "é漢z".at(-2), "é漢z".at(9));
let clean = "";
for (const ch of "a-b c") clean += ch === "-" || ch === " " ? "_" : ch;
console.log("scalars", clean, charLoop("a-b-c"));
console.log("normalize", "é".normalize() === "é", "é".normalize("NFD") === "é");
const normalization = ["\u09c7\u09be", "\u09c7\u0301\u09be", "\u0cc6\u0cc2\u0cd5", "\u1100\u1161\u11a8", "\u1100\u0301\u1161", "\u0344", "\u0958", "𝅗𝅥", "ÅΩK", "ṩ", "ᾯ", "a\u05b1\u05b0", "\u0301\u0323", "Ａﬃ¼¨", "\ufeff\0🙂"];
for (const count of [63, 64, 65, 129]) normalization.push("a" + "\u0300".repeat(count), "\u09c7\u09be".repeat(count));
for (const input of normalization) {
  console.log("normalization", JSON.stringify([input.normalize("NFC"), input.normalize("NFD"), input.normalize("NFKC"), input.normalize("NFKD")]));
}

function captures(): void {
  const rx = /^([a-z]+)-(\d+)$/i;
  const m = rx.exec("AbC-42");
  const matched = " Item-99 ".trim().match(/^item-(\d+)$/i);
  const allNums = "a12b34c56".match(/\d+/g);
  console.log("exec", rx.test("AbC-42"), rx.test("AbC-xx"), m === null ? "none" : m.join("|"), rx.exec("nope") === null);
  console.log("match", matched === null ? "none" : matched.join("|"), allNums === null ? "none" : allNums.join(","));
  const branches = /((?:ab|a)+?)(b?)$/.exec("aab");
  const empty = /^(a*)(b?)$/.exec("");
  const boundary = /\b(\w+)\b/.exec("!word!");
  const unicode = /(é|漢)+/u.exec("é漢");
  const slots = /(a)(b)(c)(d)(e)(f)(g)(h?)/.exec("abcdefg");
  console.log("capture-paths", branches === null ? "none" : branches.join("|"), empty === null ? "none" : empty.join("|"), boundary === null ? "none" : boundary.join("|"), unicode === null ? "none" : unicode.join("|"), slots === null ? "none" : slots.join("|"));
}
captures();

const scalarText = "é漢abc  ";
for (const x of [0, 1, -0.5, 2.5, -2.5, 7, NaN]) {
  console.log("positions", x, scalarText.charAt(x), scalarText.indexOf("a", x), scalarText.slice(-4, x), scalarText.substring(x, 1), scalarText.toUpperCase().codePointAt(0), scalarText.trim().length, scalarText.lastIndexOf("b"), scalarText.includes("漢"));
}
// Reading ahead and then slicing from an earlier position steps back over multibyte scalars.
const stepped = "aé漢bé漢cé漢dé漢";
console.log("steps-back", [10, 9, 6, 7, 4, 8, 2, 12].map((i) => stepped.charAt(i) + stepped.slice(i - 3, i)).join(","));

function codeUnit(text: string, position: number | undefined): number {
  // @ts-expect-error JavaScript accepts undefined and defaults its position to zero.
  return text.charCodeAt(position);
}
const codeUnitInputs = ["", "A\0z", "é漢", "😀", "😀x", "Aé😀z𐀀\u{10ffff}", "\u007f\u0080\u07ff\u0800\ud7ff\ue000\uffff\u{10000}\u{10ffff}"];
for (const text of codeUnitInputs) {
  // @ts-expect-error JavaScript also accepts an omitted position.
  console.log("code-unit-default", JSON.stringify(text), text.charCodeAt(), text.charCodeAt(undefined), codeUnit(text, undefined));
  for (const position of [-Infinity, -1e300, -4294967296, -1.5, -1, -0.5, -0, 0, 0.5, 1, 1.5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 4294967296, 1e300, Infinity, NaN]) {
    const unit: number | undefined = codeUnit(text, position);
    console.log("code-unit", position, unit, unit === undefined, Number.isNaN(unit));
  }
}

// Literal search over BMP text: `search` index and `test` per pattern and input.
const searchInputs = ["", "abc", "word words", "_word_", "é漢123", " 42", "a\nb", "a\rz", "x\n", "x\r\n", "a b", "﻿42", "ababcdaaz"];
console.log("a+", searchInputs.map((s) => `${s.search(/a+/)}${/a+/.test(s)}`).join(" "));
console.log("a|é", searchInputs.map((s) => `${s.search(/a|é/u)}${/a|é/u.test(s)}`).join(" "));
console.log("漢.*", searchInputs.map((s) => `${s.search(/漢.*/u)}${/漢.*/u.test(s)}`).join(" "));
console.log("[a-z0-9_]+", searchInputs.map((s) => `${s.search(/[a-z0-9_]+/)}${/[a-z0-9_]+/.test(s)}`).join(" "));
console.log("^a.*z$", searchInputs.map((s) => `${s.search(/^a.*z$/s)}${/^a.*z$/s.test(s)}`).join(" "));
console.log("\\bword\\b", searchInputs.map((s) => `${s.search(/\bword\b/u)}${/\bword\b/u.test(s)}`).join(" "));
console.log("\\s+\\d", searchInputs.map((s) => `${s.search(/\s+\d{1,3}/u)}${/\s+\d{1,3}/u.test(s)}`).join(" "));
console.log("[^\\w]+", searchInputs.map((s) => `${s.search(/[^\w]+/)}${/[^\w]+/.test(s)}`).join(" "));
console.log("(?:ab|cd)", searchInputs.map((s) => `${s.search(/(?:ab|cd){1,3}/)}${/(?:ab|cd){1,3}/.test(s)}`).join(" "));
console.log("a*?", searchInputs.map((s) => `${s.search(/a*?/)}${/a*?/.test(s)}`).join(" "));
console.log("[]", searchInputs.map((s) => `${s.search(/[]/)}${/[]/.test(s)}`).join(" "));
console.log("[^]", searchInputs.map((s) => `${s.search(/[^]/u)}${/[^]/u.test(s)}`).join(" "));
console.log("\\u{6f22}", searchInputs.map((s) => `${s.search(/\u{6f22}/u)}${/\u{6f22}/u.test(s)}`).join(" "));
console.log("x$", searchInputs.map((s) => `${s.search(/x$/)}${/x$/.test(s)}`).join(" "));
console.log("[\\d\\s]+", searchInputs.map((s) => `${s.search(/[\d\s]+/)}${/[\d\s]+/.test(s)}`).join(" "));
console.log("a.b", searchInputs.map((s) => `${s.search(/a.b/)}${/a.b/.test(s)}`).join(" "));

console.log("from-char-code", String.fromCharCode(-1).charCodeAt(0),
  String.fromCharCode(0xd83d, 0xde00, 65), String.fromCharCode(...[66, 0x10043]));
console.log("né😀".isWellFormed(), "né😀".toWellFormed());
const highUnit = String.fromCharCode(0xd83d);
const lowUnit = String.fromCharCode(0xde00);
const dynamicUnits: any = [highUnit, lowUnit];
console.log("paired-units", "x" + highUnit + lowUnit, highUnit + (lowUnit + "y"),
  String.fromCodePoint(0xd83d, 0xde00), String.fromCodePoint(0xd83d) + lowUnit,
  [highUnit, "", lowUnit].join(""), dynamicUnits.join(""), [highUnit, ""].join(lowUnit),
  [highUnit].join("") + lowUnit, [[highUnit], [lowUnit]].join(""),
  lowUnit.padStart(2, highUnit), highUnit.padEnd(2, lowUnit + "x"));

// Unicode casing across final-sigma contexts and every ASCII neighbour.
const casing = ["", "AbC", "Straße", "ﬀﬁﬂ", "İIıi", "ΣΑΣ", "AΣ", "AΣ́", "AΣ́A", "aͅΣ", "𐐀𐐨🙂", "\0aΣ\0", "漢É雪"];
for (let byte = 0; byte < 128; byte++) {
  const scalar = String.fromCodePoint(byte);
  casing.push(`A${scalar}Σ`, `AΣ${scalar}A`, `Σ${scalar}`);
}
for (const input of casing) console.log("case", JSON.stringify([input.toLowerCase(), input.toUpperCase()]));

const replacementTable: Record<string,string> = {a:"A", b:"B"};
console.log("callback-replace", "abba".replace(/[ab]/g, ch => replacementTable[ch]));
console.log("named-capture", /(?<word>a)/.exec("abc")?.groups?.word ?? "missing");

function splitFields(fields: string[], delimiter: string, keepDelimiter: boolean): string[] {
  if (!fields.some(field => field.includes(delimiter))) return fields;
  const result: string[] = [];
  for (const field of fields) {
    if (!field.includes(delimiter)) {
      result.push(field);
      continue;
    }
    for (const [index, piece] of field.split(delimiter).entries()) {
      if (piece !== "") result.push(keepDelimiter && index > 0 ? delimiter + piece : piece);
    }
  }
  return result;
}
console.log(JSON.stringify(splitFields(["a::b", "c"], ":", false)));
console.log(JSON.stringify(splitFields(["a::b", "c"], ":", true)));
console.log(JSON.stringify(splitFields(["a", "c"], ":", true)));

const globalPattern = new globalThis.RegExp("a", "ig");
const clonedPattern = new globalThis.RegExp(globalPattern);
clonedPattern.lastIndex = 1;
console.log(clonedPattern.source, clonedPattern.flags, clonedPattern === globalPattern,
    clonedPattern.test("Aa"), clonedPattern.lastIndex, globalPattern.lastIndex);
console.log(clonedPattern.exec("Aa") === null, clonedPattern.lastIndex);
console.log(RegExp(globalPattern) === globalPattern, new RegExp(globalPattern) === globalPattern);
const optionalPatterns: (string | undefined)[] = ["b+", undefined];
console.log(optionalPatterns.map((pattern) => new RegExp(pattern!).source).join());

// A program whose errors become dynamic only through an `any` binding, a spread or `stack` reads
// them through their dynamic views.
const rangeFailure: any = new RangeError("range");
const plainFailure = new Error("plain");
console.log(rangeFailure.code, String(rangeFailure.stack).split("\n")[0],
    JSON.stringify({ ...plainFailure }), plainFailure.stack?.split("\n")[0]);
