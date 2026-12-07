// node:string_decoder: characters and base64 groups held across writes.

import { Buffer } from "node:buffer";
import { StringDecoder } from "node:string_decoder";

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
