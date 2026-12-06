// node:querystring: Node's scanner, codecs and the order of its option reads.

import { escape, parse, stringify, unescape } from "node:querystring";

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
