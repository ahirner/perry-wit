// node:buffer: encodings, sizes, fill values, sources and the keys of a byte view.

import { Buffer } from "node:buffer";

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
// Elements of a dynamic source convert as typed array elements do, which rejects a BigInt.
const parsedSource: any = JSON.parse('[1, "2", true, null, 300]');
const bigSource: any = [1n];
try {
  Buffer.from(bigSource);
} catch (error) {
  console.log("buffer-sources", Buffer.concat([], 4).length, Buffer.from(parsedSource).toString("hex"),
    new Uint8Array(parsedSource).length, error instanceof TypeError, (error as Error).message);
}
// An array-like source with a numeric length converts, another length is empty, and a Buffer's
// JSON form converts its data.
const sources: any[] = JSON.parse('[{"length": 3, "0": 5, "1": "6"}, {"length": "2", "0": 1}, {"type": "Buffer", "data": [7]}]');
console.log("buffer-array-like", sources.map((value) => Buffer.from(value).toString("hex")).join(","));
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
// Numeric keys name only elements, so the prototype holds none of them, and an element is not
// deletable.
const viewPrototype: any = Object.getPrototypeOf(viewed);
viewPrototype["-1"] = 42;
viewPrototype["7"] = 43;
try {
  delete holder.view[0];
} catch (error) {
  console.log("buffer-delete-reject", error instanceof TypeError, viewed[0]);
}
console.log("buffer-numeric-keys", "-1" in holder.view, holder.view["-1"], "7" in holder.view, holder.view["7"],
  delete holder.view["-1"], delete holder.view[7]);
delete viewPrototype["-1"];
delete viewPrototype["7"];
// Inherited typed array methods called through any receiver keep its class and its bytes.
const parent = Buffer.from([1, 2, 3]);
const child = parent.subarray(1);
child[0] = 9;
holder.bytes = new Uint8Array(4);
holder.bytes.set(child, 1);
holder.bytes.set(JSON.parse("[7]"));
// A primitive source reads through its wrapper object.
holder.bytes.set("5", 3);
holder.bytes.set(true);
console.log("buffer-inherited", Buffer.isBuffer(child), child.toString("hex"), parent.toString("hex"),
  holder.bytes.subarray(-3).length, holder.bytes[0], holder.bytes[1], holder.bytes[2], holder.bytes[3]);
console.log("buffer-encoding", Buffer.isEncoding("UTF-8"), Buffer.isEncoding(""), Buffer.alloc(2).toString("hex"));
const unknownEncoding: string = "nope";
try {
  Buffer.from("x", unknownEncoding as Encoding);
} catch (error) {
  console.log("buffer-reject", error instanceof TypeError, (error as Error).message);
}

// A Buffer converts with its own toString and serializes with its toJSON method.
const shown: any = Buffer.from("hi");
console.log("buffer-to-primitive", String(shown), `${shown}`, shown + "", JSON.stringify(shown),
  JSON.stringify({ shown }), JSON.stringify([shown]));
const unmarked: any = Buffer.from([3, 4]);
unmarked.toJSON = undefined;
unmarked.label = "b";
console.log("buffer-to-json-hidden", JSON.stringify(unmarked));

// An array-like source is read with Get, an iterable with the iterator protocol, and each element
// converts with valueOf.
{
  let reads = 0;
  const lengthy: any = { length: 2, get 0() { reads++; return 7; }, get 1() { reads++; return 9; } };
  const valued: any = JSON.parse("[{}]");
  valued[0].valueOf = () => 5;
  function* count() { yield 1; yield 2; }
  const generated: any = count();
  const fromGenerator = new Uint8Array(generated);
  const typed: any = { valueOf() { return 6; } };
  console.log("buffer-source-protocol", Buffer.from(lengthy).toString("hex"), reads, new Uint8Array(valued)[0],
    fromGenerator.length, fromGenerator[0], fromGenerator[1], Buffer.from([typed, 2]).toString("hex"));
}

// `Buffer.from` reads an array-like source by index even when it has an iterator, which the typed
// array constructor follows, and converts what `valueOf` or `Symbol.toPrimitive` returns. ToNumber
// of a BigInt element throws, where `Number` converts it.
{
  const once = (value: number) => () => {
    let i = 0;
    return { next: () => ({ done: i++ > 0, value }) };
  };
  const both: any = { 0: 7, length: 1, [Symbol.iterator]: once(9) };
  const guarded: any = { 0: 7, length: 1, get [Symbol.iterator]() { throw new Error("iterator"); } };
  const wrapped: any = { valueOf() { return "hi"; } };
  const hinted: any = { [Symbol.toPrimitive](hint: string) { return hint; } };
  const serialized: any = { type: "Buffer", data: [1, 2] };
  // Below half of `Buffer.poolSize` an array-like is read by index, from there through its
  // iterator.
  const pooled: any = { 0: 7, length: 4096, [Symbol.iterator]: once(9) };
  const short: any = { 0: 7, length: 8, [Symbol.iterator]: once(9) };
  const indexed = Buffer.from(pooled).length;
  Buffer.poolSize = 16;
  const iteratedShort = Buffer.from(short).length;
  Buffer.poolSize = 65536;
  const big: any = JSON.parse("[1]");
  big[0] = 1n;
  let thrown = "";
  try {
    Buffer.from(big);
  } catch (error) {
    thrown = (error as Error).name;
  }
  const input: any = JSON.parse("[1,2]");
  const prototype: any = Object.getPrototypeOf(input);
  const original: any = prototype[Symbol.iterator];
  prototype[Symbol.iterator] = once(8);
  const iterated = new Uint8Array(input);
  prototype[Symbol.iterator] = original;
  console.log("buffer-source-order", Buffer.from(both).toString("hex"), new Uint8Array(both)[0],
    Buffer.from(guarded).toString("hex"), Buffer.from(wrapped).toString(), Buffer.from(hinted).toString(),
    Buffer.from(serialized).toString("hex"), thrown, Number(big[0]), iterated.length, iterated[0], indexed, iteratedShort);
}
{
  // Small results share Node's pool at offsets aligned to 8, a byte view's internal length is
  // what `from` and `concat` copy, and an ArrayBuffer source is viewed, not copied.
  class Bytes extends Uint8Array {
    get length() { return 1; }
  }
  const first = Buffer.from([1]);
  const second = Buffer.from("ab");
  const joined = Buffer.concat([first, second]);
  let fromSubclass = "";
  try {
    Buffer.from(new Bytes([5, 6]));
  } catch (error) {
    fromSubclass = (error as Error).name;
  }
  const memory = new ArrayBuffer(4);
  const view = Buffer.from(memory, 1, 2);
  view[0] = 9;
  let listItem = "";
  try {
    const items: any = JSON.parse("[0, 3]");
    items[0] = first;
    Buffer.concat(items);
  } catch (error) {
    listItem = (error as Error).message;
  }
  class ByteLen extends Uint8Array {
    get byteLength() {
      return 1;
    }
  }
  const sliced = Buffer.from([1, 2]);
  const sub = sliced.slice(0, 1);
  sub[0] = 9;
  const filled = Buffer.alloc(4);
  const filledRef = filled.fill("ab");
  const overlap = Buffer.from([1, 2, 3, 4]);
  overlap.fill(overlap.subarray(0, 2), 1);
  let fillReads = 0;
  const coerced = Buffer.alloc(3).fill({ valueOf() { fillReads++; return 65; } } as any);
  const nullProtoBytes = new Uint8Array([5, 6]);
  Object.setPrototypeOf(nullProtoBytes, null);
  const dvMem = new ArrayBuffer(4);
  new Uint8Array(dvMem).set([7, 8, 9, 10]);
  const dvFill = Buffer.alloc(3).fill(new DataView(dvMem, 1, 2) as any);
  const zeroFill = Buffer.alloc(0).fill(new Uint8Array(0));
  let emptyBigIntOmitted = "ok";
  try { Buffer.alloc(0).fill(1n as any); } catch (e) { emptyBigIntOmitted = (e as Error).name; }
  const emptyBigIntExplicit = Buffer.alloc(0).fill(1n as any, 0).length;
  const shadowedLen = Buffer.from([1, 2, 3, 4]);
  Object.defineProperty(shadowedLen, "length", { value: 1 });
  shadowedLen.fill(7);
  console.log("buffer-pool", first.buffer === second.buffer, second.byteOffset - first.byteOffset,
    joined.buffer === first.buffer, joined.byteOffset - first.byteOffset, first.buffer.byteLength, fromSubclass,
    Buffer.concat([new Bytes([5, 6])]).toString("hex"), Buffer.concat([new ByteLen([5, 6])]).toString("hex"),
    Buffer.isBuffer(sub), sliced[0], filledRef === filled, filled.toString("hex"),
    overlap.toString("hex"), coerced.toString() + ":" + fillReads,
    Buffer.concat([nullProtoBytes]).toString("hex"), Buffer.alloc(4).fill(nullProtoBytes).toString("hex"),
    dvFill.toString("hex"), zeroFill.length, emptyBigIntOmitted + ":" + emptyBigIntExplicit,
    shadowedLen[0] + "," + shadowedLen[1] + "," + shadowedLen[2] + "," + shadowedLen[3],
    new Uint8Array(memory)[1], view.length, view.buffer === memory, listItem);
}
