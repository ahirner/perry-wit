// `node:buffer`. `Buffer` is a `Uint8Array` subclass. Its encodings are utf8, hex, base64,
// base64url, latin1 (binary) and ascii; utf16le is rejected because decoding it can produce lone
// surrogates, which UTF-8 strings cannot hold. APIs that Node removed, such as `SlowBuffer`, are
// absent.

type Encoding = "utf8" | "hex" | "base64" | "base64url" | "latin1" | "ascii";

/** Node's encoding names, matched without case. */
function lookup(name: string): Encoding | "utf16le" | undefined {
  switch (name.toLowerCase()) {
    case "utf8":
    case "utf-8":
      return "utf8";
    case "hex":
      return "hex";
    case "base64":
      return "base64";
    case "base64url":
      return "base64url";
    case "latin1":
    case "binary":
      return "latin1";
    case "ascii":
      return "ascii";
    case "utf16le":
    case "utf-16le":
    case "ucs2":
    case "ucs-2":
      return "utf16le";
  }
  return undefined;
}

function encodingOf(name: string): Encoding {
  const encoding = lookup(name);
  if (encoding === undefined) {
    throw new TypeError("Unknown encoding: " + name);
  }
  if (encoding === "utf16le") {
    throw new TypeError(
      "The utf16le encoding is not supported: it can decode to lone surrogates, which UTF-8 strings cannot hold",
    );
  }
  return encoding;
}

const HEX = "0123456789abcdef";

function hexDigit(code: number): number {
  if (code >= 48 && code <= 57) {
    return code - 48;
  }
  if (code >= 97 && code <= 102) {
    return code - 87;
  }
  if (code >= 65 && code <= 70) {
    return code - 55;
  }
  return -1;
}

/** Base64 in either alphabet: other characters are skipped, and `=` ends the input. */
function base64Digit(code: number): number {
  if (code >= 65 && code <= 90) {
    return code - 65;
  }
  if (code >= 97 && code <= 122) {
    return code - 71;
  }
  if (code >= 48 && code <= 57) {
    return code + 4;
  }
  if (code === 43 || code === 45) {
    return 62;
  }
  if (code === 47 || code === 95) {
    return 63;
  }
  return -1;
}

/**
 * The UTF-16 length of `text`, which Node's latin1, hex and base64 rules count and `charCodeAt`
 * indexes; `length` counts code points.
 */
function units(text: string): number {
  let count = text.length;
  for (const char of text) {
    const code = char.codePointAt(0);
    if (code !== undefined && code > 0xffff) {
      count++;
    }
  }
  return count;
}

function encode(text: string, encoding: Encoding): Uint8Array {
  switch (encoding) {
    case "utf8":
      return new TextEncoder().encode(text);
    case "latin1":
    case "ascii": {
      const bytes = new Uint8Array(units(text));
      for (let i = 0; i < bytes.length; i++) {
        bytes[i] = text.charCodeAt(i) & 255;
      }
      return bytes;
    }
    case "hex": {
      // Decoding stops at the first pair that is not two hex digits.
      const pairs = units(text) >>> 1;
      let length = 0;
      while (length < pairs) {
        const high = hexDigit(text.charCodeAt(2 * length));
        const low = hexDigit(text.charCodeAt(2 * length + 1));
        if (high < 0 || low < 0) {
          break;
        }
        length++;
      }
      const bytes = new Uint8Array(length);
      for (let i = 0; i < length; i++) {
        bytes[i] = hexDigit(text.charCodeAt(2 * i)) * 16 + hexDigit(text.charCodeAt(2 * i + 1));
      }
      return bytes;
    }
    case "base64":
    case "base64url": {
      const digits: number[] = [];
      const length = units(text);
      for (let i = 0; i < length; i++) {
        const code = text.charCodeAt(i);
        if (code === 61) {
          break;
        }
        const digit = base64Digit(code);
        if (digit >= 0) {
          digits.push(digit);
        }
      }
      const bytes = new Uint8Array(Math.floor((digits.length * 6) / 8));
      let bits = 0;
      let count = 0;
      let next = 0;
      for (const digit of digits) {
        bits = ((bits << 6) | digit) & 0xffffff;
        count += 6;
        if (count >= 8) {
          count -= 8;
          bytes[next++] = (bits >> count) & 255;
        }
      }
      return bytes;
    }
  }
}

function decode(bytes: Uint8Array, encoding: Encoding): string {
  switch (encoding) {
    case "utf8":
      return new TextDecoder("utf-8", { ignoreBOM: true }).decode(bytes);
    case "latin1":
    case "ascii": {
      const mask = encoding === "ascii" ? 127 : 255;
      let text = "";
      for (let i = 0; i < bytes.length; i++) {
        text += String.fromCodePoint(bytes[i] & mask);
      }
      return text;
    }
    case "hex": {
      let text = "";
      for (let i = 0; i < bytes.length; i++) {
        text += HEX[bytes[i] >> 4] + HEX[bytes[i] & 15];
      }
      return text;
    }
    case "base64":
      return bytes.toBase64();
    case "base64url":
      return bytes.toBase64({ alphabet: "base64url", omitPadding: true });
  }
}

/** The bytes of a `Buffer.from` source: a string, a byte array, or an array of numbers. */
function source(value: any, encoding: string | undefined): Uint8Array {
  if (typeof value === "string") {
    // An empty encoding name means utf8 here, unlike in `toString`.
    return encode(value, encoding === undefined || encoding === "" ? "utf8" : encodingOf(encoding));
  }
  // Each element is converted with ToNumber, which copies a byte array's bytes unchanged.
  if (typeof value === "object" && (value instanceof Uint8Array || Array.isArray(value))) {
    const bytes = new Uint8Array(value.length);
    for (let i = 0; i < value.length; i++) {
      bytes[i] = Number(value[i]);
    }
    return bytes;
  }
  throw new TypeError(
    "The first argument must be a string, Buffer, Uint8Array or array of numbers; ArrayBuffer and array-like sources are not supported",
  );
}

/**
 * Node's byte count of `text` in an encoding. Hex and base64 counts come from the length alone,
 * and an unknown encoding counts as utf8.
 */
function byteLength(text: string, name: string | undefined): number {
  const encoding = name === undefined ? undefined : lookup(name);
  switch (encoding) {
    case "latin1":
    case "ascii":
      return units(text);
    case "utf16le":
      return units(text) * 2;
    case "hex":
      return units(text) >>> 1;
    case "base64":
    case "base64url": {
      let length = units(text);
      if (length > 0 && text.charCodeAt(length - 1) === 61) {
        length--;
      }
      if (length > 1 && text.charCodeAt(length - 1) === 61) {
        length--;
      }
      return (length * 3) >>> 2;
    }
  }
  return new TextEncoder().encode(text).length;
}

export class Buffer extends Uint8Array {
  /** The deprecated constructor: a zero-filled buffer of a size, or `Buffer.from(value)`. */
  constructor(value: any, encoding?: string) {
    const bytes = typeof value === "number" ? undefined : source(value, encoding);
    super(bytes === undefined ? value : bytes.length);
    if (bytes !== undefined) {
      const view: Uint8Array = this;
      view.set(bytes);
    }
  }

  static from(value: any, encoding?: string): Buffer {
    const bytes = source(value, encoding);
    const buffer = new Buffer(bytes.length);
    const view: Uint8Array = buffer;
    view.set(bytes);
    return buffer;
  }

  static alloc(size: number): Buffer {
    return new Buffer(size);
  }

  static isBuffer(value: any): boolean {
    return value instanceof Buffer;
  }

  static byteLength(text: string, encoding?: string): number {
    return byteLength(text, encoding);
  }

  static isEncoding(encoding: any): boolean {
    return typeof encoding === "string" && lookup(encoding) !== undefined;
  }

  static concat(list: Uint8Array[], totalLength?: number): Buffer {
    let length = 0;
    for (const item of list) {
      length += item.length;
    }
    const buffer = new Buffer(totalLength === undefined ? length : totalLength);
    const view: Uint8Array = buffer;
    let offset = 0;
    for (const item of list) {
      if (offset >= view.length) {
        break;
      }
      // A list that mixes buffers and plain byte arrays holds dynamic values.
      const bytes: Uint8Array = item;
      view.set(bytes.subarray(0, view.length - offset), offset);
      offset += bytes.length;
    }
    return buffer;
  }

  /** Node clamps the range before it reads the encoding, and a negative start reads from 0. */
  toString(encoding?: string, start?: number, end?: number): string {
    const view: Uint8Array = this;
    const length = view.length;
    let from = 0;
    if (start !== undefined && start > 0) {
      if (start >= length) {
        return "";
      }
      from = Math.trunc(start);
    }
    const to = end === undefined || end > length ? length : Math.trunc(end) || 0;
    if (to <= from) {
      return "";
    }
    return decode(view.subarray(from, to), encoding === undefined ? "utf8" : encodingOf(encoding));
  }
}

/** The module object of `import buffer from "node:buffer"`. */
export default { Buffer };
