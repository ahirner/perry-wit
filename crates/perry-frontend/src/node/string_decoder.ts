// `node:string_decoder`, over the encodings of `node:buffer`. utf8 keeps an incomplete character
// and base64 an incomplete 3-byte group for the next write; `end` flushes them.

import { Buffer } from "node:buffer";

/** Node's name for an encoding that `Buffer.from` accepts. */
function canonical(name: string | undefined): string {
  const lower = name === undefined ? "" : name.toLowerCase();
  if (lower === "" || lower === "utf-8") {
    return "utf8";
  }
  return lower === "binary" ? "latin1" : lower;
}

export class StringDecoder {
  encoding: string;
  private utf8: TextDecoder;
  private pending: Uint8Array;

  constructor(encoding?: string) {
    // `Buffer.from` throws for unknown and unsupported encodings.
    Buffer.from("", encoding);
    this.encoding = canonical(encoding);
    this.utf8 = new TextDecoder("utf-8", { ignoreBOM: true });
    this.pending = new Uint8Array(0);
  }

  write(buffer: any): string {
    if (typeof buffer === "string") {
      return buffer;
    }
    const bytes: Uint8Array = buffer;
    if (this.encoding === "utf8") {
      return this.utf8.decode(bytes, { stream: true });
    }
    if (this.encoding !== "base64" && this.encoding !== "base64url") {
      return Buffer.from(bytes).toString(this.encoding);
    }
    const all = new Uint8Array(this.pending.length + bytes.length);
    all.set(this.pending);
    all.set(bytes, this.pending.length);
    const complete = all.length - (all.length % 3);
    this.pending = all.slice(complete);
    return Buffer.from(all.subarray(0, complete)).toString(this.encoding);
  }

  end(buffer?: any): string {
    const text = buffer === undefined ? "" : this.write(buffer);
    if (this.encoding === "utf8") {
      return text + this.utf8.decode(new Uint8Array(0));
    }
    const rest = Buffer.from(this.pending).toString(this.encoding);
    this.pending = new Uint8Array(0);
    return text + rest;
  }
}

/** The module object of `import stringDecoder from "node:string_decoder"`. */
export default { StringDecoder };
