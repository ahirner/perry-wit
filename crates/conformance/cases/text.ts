// String operations, UTF-16 code units, regex search, scalar iteration and the Node modules
// buffer, string_decoder, querystring and path.

import { Buffer } from "node:buffer";
import path from "node:path";
import { escape, parse, stringify, unescape } from "node:querystring";
import { StringDecoder } from "node:string_decoder";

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

type Encoding = "utf8" | "hex" | "base64" | "base64url" | "latin1" | "ascii";
const encodings: Encoding[] = ["utf8", "hex", "base64", "base64url", "latin1", "ascii"];
for (const encoding of encodings) {
  const bytes = Buffer.from("x🌍é=", encoding);
  console.log("buffer", encoding, bytes.length, bytes.toString("hex"), bytes.toString(encoding),
    Buffer.byteLength("x🌍é=", encoding));
}
console.log("buffer-decode", Buffer.from("0aFFg1", "hex").toString("base64"),
  Buffer.from("aGV sbG8", "base64").toString(), Buffer.from([0xef, 0xbb, 0xbf, 0x41]).toString(),
  Buffer.from("ŁŁ", "hex").toString("hex"), Buffer.from("QU\u013dJD", "base64").toString("hex"));
console.log("buffer-fill", Buffer.alloc(5, 65).toString(), Buffer.alloc(5, "é", "latin1").toString("hex"),
  Buffer.alloc(5, "6162", "hex").toString(), Buffer.alloc(3, new Uint8Array([1, 2])).toString("hex"),
  new Buffer(2.5).length);
const invalidSizes: any[] = JSON.parse('[-1, "3", 9007199254740992]');
for (const size of [NaN, ...invalidSizes]) {
  try {
    Buffer.alloc(size);
  } catch (error) {
    console.log("buffer-size", (error as Error).name, (error as Error).message);
  }
}
try {
  Buffer.alloc(5, "zz", "hex");
} catch (error) {
  console.log("buffer-fill-reject", (error as Error).name, (error as Error).message);
}
const joined = Buffer.concat([Buffer.from("ab"), new Uint8Array([99]), Buffer.from([100, 356, -1])], 5);
joined[0] = 65;
console.log("buffer-concat", joined.toString("utf8", 0, 4), joined.toString("hex", -2, 99),
  joined instanceof Uint8Array, Buffer.isBuffer(joined), Buffer.isBuffer(new Uint8Array(1)));
// A byte view's element keys convert written values; other numeric keys name no property.
const viewed = Buffer.from([42, 1, 2]);
const holder: any = JSON.parse('{"text": "7", "flag": true}');
holder.view = viewed;
holder.view["0"] = holder.text;
holder.view[1] = holder.flag;
holder.view["-1"] = 5;
holder.view["1.5"] = 5;
holder.view["01"] = 5;
holder.view.extra = "x";
Object.defineProperty(viewed, "2", { value: 9 });
for (const key of ["0", "-1", "3"]) {
  try {
    Object.defineProperty(viewed, key, { value: 3, writable: false });
  } catch (error) {
    console.log("buffer-define-reject", (error as Error).name, (error as Error).message);
  }
}
console.log("buffer-properties", viewed.toString("hex"), holder.view["-1"], holder.view["1.5"],
  Object.keys(viewed).join(","));
// Inherited typed array methods called through any receiver keep its class and its bytes.
const parent = Buffer.from([1, 2, 3]);
const child = parent.subarray(1);
child[0] = 9;
holder.bytes = new Uint8Array(4);
holder.bytes.set(child, 1);
holder.bytes.set(JSON.parse("[7]"));
console.log("buffer-inherited", Buffer.isBuffer(child), child.toString("hex"), parent.toString("hex"),
  holder.bytes.subarray(-3).length, holder.bytes[0], holder.bytes[1], holder.bytes[2], holder.bytes[3]);
console.log("buffer-encoding", Buffer.isEncoding("UTF-8"), Buffer.isEncoding(""), Buffer.alloc(2).toString("hex"));
const unknownEncoding: string = "nope";
try {
  Buffer.from("x", unknownEncoding as Encoding);
} catch (error) {
  console.log("buffer-reject", error instanceof TypeError, (error as Error).message);
}

const utf8 = new StringDecoder("utf-8");
const base64 = new StringDecoder("base64");
let utf8Text = "";
let base64Text = "";
for (const piece of [[0xf0, 0x9f], [0x8c, 0x8d, 0xc3], [0xa9, 0x41]]) {
  utf8Text += "|" + utf8.write(Buffer.from(piece));
  base64Text += "|" + base64.write(Buffer.from(piece));
}
console.log("decoder", utf8.encoding, utf8Text + "|" + utf8.end(Buffer.from([0xe2])), base64.encoding,
  base64Text + "|" + base64.end());
// A held character is decoded whole once a later write completes or interrupts it.
for (const pieces of [[[0xe0, 0x80], [0xaf]], [[0xff, 0xc3], [0xa9]], [[0xf0, 0x9f, 0x98], [0x41]]]) {
  const decoder = new StringDecoder("utf8");
  const parts = pieces.map((piece) => decoder.write(Buffer.from(piece)));
  console.log("decoder-boundaries", JSON.stringify(parts), JSON.stringify(decoder.end()));
}

const query = parse("a=1&a=2+3&b=%zz&c=%E2%9C%93&&d&e=5", undefined, undefined, { maxKeys: 5 });
console.log("querystring", JSON.stringify(query), JSON.stringify(parse("x:1;y:2", ";", ":")));
console.log("querystring-stringify", stringify({ a: ["1", "x y"], b: true, c: "", d: null }),
  stringify({ k: "v" }, ";", ":"));
// Node calls a custom codec without a receiver.
class Receiver {
  encodeURIComponent(text: string): string {
    return this === undefined ? "standalone" : "method";
  }
  decodeURIComponent(text: string): string {
    return this === undefined ? "standalone" : "method";
  }
}
console.log("querystring-codec", stringify({ a: "B" }, "&", "=", new Receiver()),
  JSON.stringify(parse("a=b", "&", "=", new Receiver())));
console.log("querystring-escape", escape("a b/✓"), unescape("a%20b%zz"), unescape("a+b%41", true));
// Node's test for its default scanner reads the options first, then its general scanner reads
// a numeric maxKeys three times and a decoder twice.
let maxKeysReads = 0;
const countedLimit = {
  get maxKeys() {
    maxKeysReads++;
    return 1;
  },
};
let decoderReads = 0;
const countedDecoder = {
  get decodeURIComponent() {
    decoderReads++;
    return (text: string) => text.toUpperCase();
  },
};
console.log("querystring-option-reads", JSON.stringify(parse("a=1&b=2", "&", "=", countedLimit)), maxKeysReads,
  JSON.stringify(parse("a=b", undefined, undefined, countedDecoder)), decoderReads);

console.log("path", path.join("/a/b", "../c", "./d"), path.dirname("/a/b/c/"),
  path.normalize("a//b/../c/"), path.basename("/x/y.ts", ".ts"), path.extname("a.b.c"),
  JSON.stringify(path.parse("/home/u/f.txt")), path.format({ dir: "/d", name: "n", ext: ".e" }),
  path.isAbsolute("./x"), path.sep);
