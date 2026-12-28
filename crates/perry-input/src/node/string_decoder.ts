// `node:string_decoder`, over the encodings of `node:buffer`. utf8 keeps an incomplete character
// and base64 an incomplete 3-byte group for the next write; `end` flushes them. utf8 follows
// Node's decoder: a held character is decoded once the next write completes it or interrupts it
// with a byte that does not continue it.

import { Buffer } from "node:buffer";

/** Node's name for an encoding that `Buffer.from` accepts. */
function canonical(name: string | undefined): string {
  const lower = name === undefined ? "" : name.toLowerCase();
  if (lower === "" || lower === "utf-8") {
    return "utf8";
  }
  return lower === "binary" ? "latin1" : lower;
}

/** The length of the UTF-8 character that `lead` starts, or 0 for a byte that starts none. */
function sequenceLength(lead: number): number {
  if ((lead & 0xe0) === 0xc0) {
    return 2;
  }
  if ((lead & 0xf0) === 0xe0) {
    return 3;
  }
  if ((lead & 0xf8) === 0xf0) {
    return 4;
  }
  return 0;
}

function continues(byte: number): boolean {
  return (byte & 0xc0) === 0x80;
}

export class StringDecoder {
  encoding: string;
  private utf8: TextDecoder;
  /** The bytes held for the next write: an incomplete utf8 character or base64 group. */
  private pending: Uint8Array;
  /** The bytes that would complete the held utf8 character. */
  private missing: number;

  constructor(encoding?: string) {
    // `Buffer.from` throws for unknown and unsupported encodings.
    Buffer.from("", encoding);
    this.encoding = canonical(encoding);
    this.utf8 = new TextDecoder("utf-8", { ignoreBOM: true });
    this.pending = new Uint8Array(0);
    this.missing = 0;
  }

  write(buffer: any): string {
    if (typeof buffer === "string") {
      return buffer;
    }
    const bytes: Uint8Array = buffer;
    if (this.encoding === "utf8") {
      return this.writeUtf8(bytes);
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
    const rest =
      this.encoding === "utf8" ? this.utf8.decode(this.pending) : Buffer.from(this.pending).toString(this.encoding);
    this.pending = new Uint8Array(0);
    this.missing = 0;
    return text + rest;
  }

  private writeUtf8(bytes: Uint8Array): string {
    let start = 0;
    let completed = "";
    if (this.missing > 0) {
      let taken = Math.min(bytes.length, this.missing);
      for (let i = 0; i < taken; i++) {
        if (!continues(bytes[i])) {
          taken = i;
          this.missing = 0;
          break;
        }
      }
      if (this.missing > 0) {
        this.missing -= taken;
      }
      const held = new Uint8Array(this.pending.length + taken);
      held.set(this.pending);
      held.set(bytes.subarray(0, taken), this.pending.length);
      this.pending = held;
      start = taken;
      if (this.missing > 0) {
        return "";
      }
      completed = this.utf8.decode(this.pending);
      this.pending = new Uint8Array(0);
    }
    let end = bytes.length;
    if (end > start && bytes[end - 1] >= 0x80) {
      // Hold the character that the last bytes begin, unless they cannot be its start.
      let held = 0;
      for (let i = end - 1; ; i--) {
        held++;
        if (continues(bytes[i])) {
          if (held >= 4 || i === start) {
            held = 0;
            break;
          }
          continue;
        }
        const length = sequenceLength(bytes[i]);
        if (length === 0 || held >= length) {
          held = 0;
        } else {
          this.missing = length - held;
        }
        break;
      }
      end -= held;
      this.pending = bytes.slice(end);
    }
    return completed + this.utf8.decode(bytes.subarray(start, end));
  }
}

/** The module object of `import stringDecoder from "node:string_decoder"`. */
export default { StringDecoder };
