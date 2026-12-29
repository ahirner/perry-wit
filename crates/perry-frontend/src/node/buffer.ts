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
const MAX_LENGTH = 9007199254740991;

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

/** A digit of either base64 alphabet, or -1. */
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

/** The UTF-16 code units of `text`, which Node's latin1, hex and base64 rules read, in one pass. */
function codeUnits(text: string): number[] {
  const units: number[] = [];
  for (const char of text) {
    const unit = char.charCodeAt(0);
    units.push(unit);
    if (unit >= 0xd800 && unit <= 0xdbff) {
      units.push(char.charCodeAt(1));
    }
  }
  return units;
}

/** Latin1, hex and base64 read the low byte of each code unit, so `"Ł"` reads as `"A"`. */
function encode(text: string, encoding: Encoding): Uint8Array {
  if (encoding === "utf8") {
    return new TextEncoder().encode(text);
  }
  const units = codeUnits(text);
  switch (encoding) {
    case "latin1":
    case "ascii": {
      const bytes = new Uint8Array(units.length);
      for (let i = 0; i < bytes.length; i++) {
        bytes[i] = units[i] & 255;
      }
      return bytes;
    }
    case "hex": {
      // Decoding stops at the first pair that is not two hex digits.
      const bytes = new Uint8Array(units.length >>> 1);
      let length = 0;
      while (length < bytes.length) {
        const high = hexDigit(units[2 * length] & 255);
        const low = hexDigit(units[2 * length + 1] & 255);
        if (high < 0 || low < 0) {
          break;
        }
        bytes[length++] = high * 16 + low;
      }
      return bytes.subarray(0, length);
    }
    case "base64":
    case "base64url": {
      // The digits of either alphabet up to the first `=`, skipping other characters.
      const bytes = new Uint8Array(Math.floor((units.length * 6) / 8));
      let bits = 0;
      let held = 0;
      let length = 0;
      for (const unit of units) {
        const code = unit & 255;
        if (code === 61) {
          break;
        }
        const digit = base64Digit(code);
        if (digit < 0) {
          continue;
        }
        bits = ((bits << 6) | digit) & 0xffffff;
        held += 6;
        if (held >= 8) {
          held -= 8;
          bytes[length++] = (bits >> held) & 255;
        }
      }
      return bytes.subarray(0, length);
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

/** The encoding of a string argument: as in `toString`, except that an empty name means utf8. */
function stringEncoding(encoding: string | undefined): Encoding {
  return encoding === undefined || encoding === "" ? "utf8" : encodingOf(encoding);
}

/**
 * Node's pool for small buffers: an `ArrayBuffer` of `poolSize` bytes and 64 bytes of padding
 * that aligns it. `Buffer.from`, `Buffer.concat` and `Buffer.allocUnsafe` cut their results from
 * it, at offsets aligned to 8. Node creates the first pool when it loads `node:buffer`, with the
 * default `Buffer.poolSize`; here it is created at its first use, with that size.
 */
let allocPool: ArrayBuffer | undefined;
let poolSize = 65536;
let poolOffset = 0;

function createPool(size: number): ArrayBuffer {
  poolSize = size;
  poolOffset = 0;
  const pool = new ArrayBuffer(size === 0 ? 0 : size + 64);
  allocPool = pool;
  return pool;
}

/** The pool, replaced by a new one of `Buffer.poolSize` bytes when `size` bytes do not fit. */
function poolFor(size: number): ArrayBuffer {
  let pool = allocPool === undefined ? createPool(65536) : allocPool;
  if (size > poolSize - poolOffset) {
    pool = createPool(Buffer.poolSize);
  }
  return pool;
}

/** Moves the pool offset past `size` bytes, to the next multiple of 8. */
function advancePool(size: number): void {
  poolOffset += size;
  if (poolOffset & 7) {
    poolOffset |= 7;
    poolOffset++;
  }
}

/** Node's `allocate`: `size` bytes from the pool below half of `Buffer.poolSize`. */
function allocate(size: number): Buffer {
  if (size <= 0) {
    return new Buffer(0);
  }
  if (!(size < Buffer.poolSize >>> 1)) {
    return new Buffer(size);
  }
  const buffer = new Buffer(poolFor(size), poolOffset, size);
  advancePool(size);
  return buffer;
}

/**
 * The bytes of Node's `Buffer.from`, in the order of its `from` and `fromObject`, as a view that
 * the `Buffer` constructor shares.
 */
function from(value: any, encodingOrOffset: any, length: any): Uint8Array {
  if (typeof value === "string") {
    return fromString(value, encodingOrOffset);
  }
  if (typeof value === "object" && value !== null) {
    if (value instanceof ArrayBuffer) {
      return fromArrayBuffer(value, encodingOrOffset, length);
    }
    const valueOf: any = value.valueOf && value.valueOf();
    if (
      valueOf !== null &&
      valueOf !== undefined &&
      valueOf !== value &&
      (typeof valueOf === "string" || typeof valueOf === "object")
    ) {
      return from(valueOf, encodingOrOffset, length);
    }
    if (value.length !== undefined || value.buffer instanceof ArrayBuffer) {
      return typeof value.length === "number" ? fromArrayLike(value) : new Uint8Array(0);
    }
    if (value.type === "Buffer" && Array.isArray(value.data)) {
      return fromArrayLike(value.data);
    }
    if (typeof value[Symbol.toPrimitive] === "function") {
      const primitive: any = Reflect.apply(value[Symbol.toPrimitive], value, ["string"]);
      if (typeof primitive === "string") {
        return fromString(primitive, encodingOrOffset);
      }
    }
  }
  throw new TypeError(
    "The first argument must be of type string or an instance of Buffer, ArrayBuffer, or Array or an Array-like Object. " +
      receivedNonString(value),
  );
}

/**
 * Node's `fromString` and `fromStringFast`: a string whose bytes are below half of
 * `Buffer.poolSize`, by its length or at most 4 bytes per code unit, is encoded into the pool.
 */
function fromString(text: string, encoding: any): Uint8Array {
  const name = !encoding || encoding === "utf8" || typeof encoding !== "string" ? "utf8" : encodingOf(encoding);
  if (text.length === 0) {
    return new Uint8Array(0);
  }
  const maxLength = Buffer.poolSize >>> 1;
  let length = text.length;
  if (length >= maxLength) {
    return createFromString(text, name, byteLength(text, name));
  }
  length *= 4;
  if (length >= maxLength) {
    length = byteLength(text, name);
  }
  if (length >= maxLength) {
    return createFromString(text, name, length);
  }
  const pool = poolFor(length);
  const bytes = encode(text, name);
  const view = new Uint8Array(pool, poolOffset, bytes.length);
  view.set(bytes);
  advancePool(bytes.length);
  return view;
}

/** Node's `createFromString`: the bytes written into a buffer of the counted `length`. */
function createFromString(text: string, encoding: Encoding, length: number): Uint8Array {
  const bytes = encode(text, encoding);
  const view = new Uint8Array(new ArrayBuffer(length), 0, bytes.length);
  view.set(bytes);
  return view;
}

/** Node's `fromArrayBuffer`: a view of `value`, whose offset and length it checks. */
function fromArrayBuffer(value: ArrayBuffer, byteOffset: any, length: any): Uint8Array {
  let offset = byteOffset === undefined ? 0 : +byteOffset;
  if (Number.isNaN(offset)) {
    offset = 0;
  }
  const maxLength = value.byteLength - offset;
  if (maxLength < 0) {
    throw new RangeError('"offset" is outside of buffer bounds');
  }
  if (length === undefined) {
    return new Uint8Array(value, offset);
  }
  let count = +length;
  if (!(count > 0)) {
    count = 0;
  } else if (count > maxLength) {
    throw new RangeError('"length" is outside of buffer bounds');
  }
  return new Uint8Array(value, offset, count);
}

/**
 * Node's `fromArrayLike`. It reads `length` once; below half of `Buffer.poolSize` it fills a
 * buffer from the pool as `TypedArray.prototype.set` does, without reading the source's
 * iterator, and a longer source goes through the typed array constructor, which follows it.
 */
function fromArrayLike(value: any): Uint8Array {
  const length: any = value.length;
  if (length <= 0) {
    return new Uint8Array(0);
  }
  if (!(length < Buffer.poolSize >>> 1)) {
    return new Uint8Array(value);
  }
  const view = new Uint8Array(poolFor(length), poolOffset, length);
  setFrom(view, value, 0);
  advancePool(length);
  return view;
}

/** Return `value` as a genuine `Uint8Array` by internal brand (regardless of prototype), or `undefined`. */
function asUint8Array(value: unknown): Uint8Array | undefined {
  if (!ArrayBuffer.isView(value)) {
    return undefined;
  }
  try {
    const bytes: Uint8Array = value as any;
    if (bytes.byteLength >= 0) {
      return bytes;
    }
  } catch {}
  return undefined;
}

/**
 * `TypedArray.prototype.set(source, offset)` as Node's primordial calls it: a byte view copies
 * its internal length, without reading `length`; another source reads `length`, then each
 * element. Either throws when it does not fit.
 */
function setFrom(target: Uint8Array, source: any, offset: number): void {
  const bytes = asUint8Array(source);
  if (bytes !== undefined) {
    if (bytes.byteLength + offset > target.byteLength) {
      throw new RangeError("offset is out of bounds");
    }
    Uint8Array.prototype.set.call(target, bytes, offset);
    return;
  }
  const length = Math.min(Math.max(Math.trunc(+source.length) || 0, 0), MAX_LENGTH);
  if (length + offset > target.byteLength) {
    throw new RangeError("offset is out of bounds");
  }
  for (let i = 0; i < length; i++) {
    target[offset + i] = source[i];
  }
}

/**
 * Node's byte count of `text` in an encoding. Hex and base64 counts come from the length alone,
 * and an unknown encoding counts as utf8.
 */
function byteLength(text: string, name: string | undefined): number {
  const encoding = name === undefined ? undefined : lookup(name);
  if (encoding === undefined || encoding === "utf8") {
    return new TextEncoder().encode(text).length;
  }
  const units = codeUnits(text);
  switch (encoding) {
    case "latin1":
    case "ascii":
      return units.length;
    case "utf16le":
      return units.length * 2;
    case "hex":
      return units.length >>> 1;
    case "base64":
    case "base64url": {
      let length = units.length;
      if (length > 0 && units[length - 1] === 61) {
        length--;
      }
      if (length > 1 && units[length - 1] === 61) {
        length--;
      }
      return (length * 3) >>> 2;
    }
  }
}

/** Node's type error for an argument that is not `expected`; `value` may be of any type. */
function invalidArgument(name: string, expected: string, value: unknown): TypeError {
  return new TypeError("The " + name + " must be " + expected + ". " + received(value));
}

/** Node's `Received ...` description of an argument in a type error. */
function received(value: any): string {
  if (typeof value === "string") {
    let shown = quoted(value);
    if (shown.length > 28) {
      shown = shown.slice(0, 25) + "...";
    }
    return "Received type string (" + shown + ")";
  }
  return receivedNonString(value);
}

/** [received] of a value that is not a string, which needs no quoting. */
function receivedNonString(value: any): string {
  if (value === undefined || value === null) {
    return "Received " + value;
  }
  if (typeof value === "function") {
    return "Received function " + value.name;
  }
  if (typeof value === "object") {
    return "Received an instance of " + value.constructor.name;
  }
  let shown = typeof value === "bigint" ? value + "n" : Object.is(value, -0) ? "-0" : String(value);
  if (shown.length > 28) {
    shown = shown.slice(0, 25) + "...";
  }
  return "Received type " + typeof value + " (" + shown + ")";
}

/** A string as `util.inspect` quotes it: in single quotes unless the text holds one. */
function quoted(text: string): string {
  let quote = "'";
  if (text.includes("'")) {
    if (!text.includes('"')) {
      quote = '"';
    } else if (!text.includes("`") && !text.includes("${")) {
      quote = "`";
    }
  }
  let body = "";
  for (const char of text) {
    const code = char.charCodeAt(0);
    if (char === quote || char === "\\") {
      body += "\\" + char;
    } else if (code === 8) {
      body += "\\b";
    } else if (code === 9) {
      body += "\\t";
    } else if (code === 10) {
      body += "\\n";
    } else if (code === 12) {
      body += "\\f";
    } else if (code === 13) {
      body += "\\r";
    } else if (code < 0x20 || (code >= 0x7f && code <= 0x9f)) {
      body += "\\x" + HEX[code >> 4].toUpperCase() + HEX[code & 15].toUpperCase();
    } else {
      body += char;
    }
  }
  return quote + body + quote;
}

/**
 * A length argument `name` that passes Node's check: a number from 0 to `MAX_LENGTH`, and an
 * integer when `integer` is set (a fractional size truncates).
 */
function checkedLength(value: any, name: string, integer: boolean): number {
  if (typeof value !== "number") {
    throw new TypeError('The "' + name + '" argument must be of type number. ' + received(value));
  }
  let range = "";
  if (integer && !Number.isInteger(value)) {
    range = "an integer";
  } else if (!(value >= 0 && value <= MAX_LENGTH)) {
    range = ">= 0 && <= " + MAX_LENGTH;
  }
  if (range !== "") {
    // Node separates the digits of an integer beyond 2^32 in groups of three.
    let shown = String(value);
    if (Number.isInteger(value) && Math.abs(value) > 4294967296) {
      const start = value < 0 ? 1 : 0;
      let grouped = "";
      let end = shown.length;
      for (; end >= start + 4; end -= 3) {
        grouped = "_" + shown.slice(end - 3, end) + grouped;
      }
      shown = shown.slice(0, end) + grouped;
    }
    throw new RangeError('The value of "' + name + '" is out of range. It must be ' + range + ". Received " + shown);
  }
  return value;
}

/** The encoding argument of `fill`, which may also be `null`. */
function fillEncoding(encoding: any): Encoding {
  if (encoding === undefined || encoding === null) {
    return "utf8";
  }
  if (typeof encoding !== "string") {
    throw new TypeError('The "encoding" argument must be of type string. ' + received(encoding));
  }
  return stringEncoding(encoding);
}

/** Single-byte numeric fast path for `Buffer.prototype.fill(string)`, or -1 if multi-byte. */
function singleByteFill(text: string, norm: Encoding): number {
  if (text.length === 0) {
    return 0;
  }
  if (text.length === 1) {
    const code = text.codePointAt(0);
    if (code !== undefined) {
      if (norm === "utf8" || norm === "ascii") {
        if (code < 128) {
          return code;
        }
      } else if (norm === "latin1" && code <= 0xffff) {
        return code & 255;
      }
    }
  }
  return -1;
}

/** `buffer.fill(value, 0, buffer.length, encoding)` for a fill value other than 0. */
function fillBytes(view: Uint8Array, value: unknown, encoding: unknown): void {
  let bytes: Uint8Array;
  if (typeof value === "string") {
    const name = fillEncoding(encoding);
    if (view.length === 0) {
      return;
    }
    if (value === "") {
      Uint8Array.prototype.fill.call(view, 0);
      return;
    }
    bytes = encode(value, name);
  } else if (ArrayBuffer.isView(value)) {
    if (view.length === 0) {
      return;
    }
    const typed = asUint8Array(value);
    if (typed !== undefined) {
      bytes = typed;
    } else {
      const dv: DataView = value as any;
      bytes = new Uint8Array(dv.buffer, dv.byteOffset, dv.byteLength);
    }
    if (bytes.buffer === view.buffer) {
      bytes = Uint8Array.prototype.slice.call(bytes);
    }
  } else {
    if (typeof value === "bigint") {
      throw new TypeError("Cannot convert a BigInt value to a number");
    }
    if (typeof value === "symbol") {
      throw new TypeError("Cannot convert a Symbol value to a number");
    }
    Uint8Array.prototype.fill.call(view, +(value as any));
    return;
  }
  if (bytes.length === 0) {
    let shown =
      typeof value === "string" ? quoted(value) : value instanceof Buffer ? "<Buffer >" : "Uint8Array(0) []";
    if (shown.length > 128) {
      shown = shown.slice(0, 128) + "...";
    }
    throw new TypeError("The argument 'value' is invalid. Received " + shown);
  }
  for (let i = 0; i < view.length; i++) {
    view[i] = bytes[i % bytes.length];
  }
}

export class Buffer extends Uint8Array {
  /** The size of Node's preallocated pool, which `Buffer.from` reads on each call. */
  static poolSize = 65536;

  /** The deprecated constructor: `Buffer.alloc(size)` for a number, else `Buffer.from`. */
  constructor(value: any, encodingOrOffset?: any, length?: any) {
    if (typeof value === "number") {
      if (typeof encodingOrOffset === "string") {
        throw new TypeError('The "string" argument must be of type string. ' + received(value));
      }
      super(checkedLength(value, "size", false));
    } else {
      const bytes = from(value, encodingOrOffset, length);
      super(bytes.buffer, bytes.byteOffset, bytes.length);
    }
  }

  static from(value: any, encodingOrOffset?: any, length?: any): Buffer {
    if (typeof value === "number") {
      throw new TypeError(
        "The first argument must be of type string or an instance of Buffer, ArrayBuffer, or Array or an Array-like Object. " +
          received(value),
      );
    }
    return new Buffer(value, encodingOrOffset, length);
  }

  static alloc(size: any, fill?: any, encoding?: any): Buffer {
    const buffer = new Buffer(checkedLength(size, "size", false));
    if (fill !== undefined && fill !== 0 && size > 0) {
      fillBytes(buffer, fill, encoding);
    }
    return buffer;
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

  /**
   * Node's `concat`: the items must be byte views, whose internal lengths it sums and copies. A
   * given length truncates the last item copied or fills the rest with zeros.
   */
  static concat(value: unknown, totalLength?: any): Buffer {
    if (!Array.isArray(value)) {
      throw invalidArgument('"list" argument', "an instance of Array", value);
    }
    const list: any[] = value;
    if (list.length === 0) {
      return new Buffer(0);
    }
    let length = 0;
    if (totalLength !== undefined) {
      length = checkedLength(totalLength, "length", true);
    }
    for (let i = 0; i < list.length; i++) {
      const item = list[i];
      const bytes = asUint8Array(item);
      if (bytes === undefined) {
        throw invalidArgument('"list[' + i + ']" argument', "an instance of Buffer or Uint8Array", item);
      }
      if (totalLength === undefined) {
        length += bytes.byteLength;
      }
    }
    const buffer = allocate(length);
    const target: Uint8Array = buffer;
    let offset = 0;
    for (let i = 0; i < list.length; i++) {
      const bytes: Uint8Array = list[i];
      const count = bytes.byteLength;
      if (totalLength !== undefined && offset + count > length) {
        const prefix = Uint8Array.prototype.subarray.call(bytes, 0, length - offset);
        Uint8Array.prototype.set.call(target, prefix, offset);
        offset = length;
        break;
      }
      Uint8Array.prototype.set.call(target, bytes, offset);
      offset += count;
    }
    if (offset < length) {
      Uint8Array.prototype.fill.call(target, 0, offset, length);
    }
    return buffer;
  }

  /** Node's `Buffer.prototype.slice` returns a shared-memory Buffer view. */
  slice(start?: any, end?: any): Buffer {
    const view: any = this;
    return view.subarray(start, end);
  }

  /** Node's `Buffer.prototype.fill`: fills a range with a string, byte view, or number and returns `this`. */
  fill(value: any, offset?: any, end?: any, encoding?: any): Buffer {
    const view: Uint8Array = this;
    const self: any = this;
    let enc: any = encoding;
    let startArg: any = offset;
    let endArg: any = end;
    let fillVal: any = value;
    if (typeof fillVal === "string") {
      if (startArg === undefined || typeof startArg === "string") {
        enc = startArg;
        startArg = 0;
        endArg = self.length;
      } else if (typeof endArg === "string") {
        enc = endArg;
        endArg = self.length;
      }
      const norm = fillEncoding(enc);
      const byte = singleByteFill(fillVal, norm);
      if (byte >= 0) {
        fillVal = byte;
      }
    } else {
      enc = undefined;
    }
    let start = 0;
    let rawEnd: any;
    if (startArg === undefined) {
      start = 0;
      rawEnd = self.length;
    } else {
      start = checkedLength(startArg, "offset", true);
      if (endArg === undefined) {
        rawEnd = self.length;
      } else {
        const rawLen: any = self.length;
        const checkedEnd = checkedLength(endArg, "end", true);
        if (checkedEnd > rawLen) {
          throw new RangeError(
            'The value of "end" is out of range. It must be >= 0 && <= ' + (+rawLen) + ". Received " + checkedEnd,
          );
        }
        rawEnd = checkedEnd;
      }
      if (start >= rawEnd) {
        return this;
      }
    }
    if (typeof fillVal === "number") {
      const byteLen = view.byteLength;
      const fillLength = rawEnd - start;
      if (start > rawEnd || fillLength + start > byteLen) {
        throw new RangeError("Attempt to write outside buffer bounds");
      }
      const stop = +rawEnd;
      Uint8Array.prototype.fill.call(view, +fillVal, start, stop);
      return this;
    }
    const rawStop = +rawEnd;
    const stop = Number.isNaN(rawStop) ? 0 : Math.trunc(rawStop);
    if (start > stop || stop < 0 || stop > view.byteLength) {
      throw new RangeError("Attempt to write outside buffer bounds");
    }
    fillBytes(Uint8Array.prototype.subarray.call(view, start, stop), fillVal, enc);
    return this;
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
    const bytes = Uint8Array.prototype.subarray.call(view, from, to);
    return decode(bytes, encoding === undefined ? "utf8" : encodingOf(encoding));
  }

  toJSON(): { type: "Buffer"; data: number[] } {
    const view: Uint8Array = this;
    const data: number[] = [];
    for (let index = 0; index < view.length; index++) {
      data.push(view[index]);
    }
    return { type: "Buffer", data };
  }
}

/** The module object of `import buffer from "node:buffer"`. */
export default { Buffer };
