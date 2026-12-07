// Copyright Joyent, Inc. and other Node contributors.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the
// "Software"), to deal in the Software without restriction, including
// without limitation the rights to use, copy, modify, merge, publish,
// distribute, sublicense, and/or sell copies of the Software, and to permit
// persons to whom the Software is furnished to do so, subject to the
// following conditions:
//
// The above copyright notice and this permission notice shall be included
// in all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
// MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN
// NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
// DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
// OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
// USE OR OTHER DEALINGS IN THE SOFTWARE.

// `node:querystring`. `parse` follows Node's scanner, counting code points where Node counts
// UTF-16 units; separators and escapes are compared whole, so the result is the same.

import { Buffer } from "node:buffer";

type Value = string | number | bigint | boolean | null | undefined;
export interface ParsedUrlQuery {
  [key: string]: string | string[] | undefined;
}
export interface ParsedUrlQueryInput {
  [key: string]: Value | readonly Value[];
}
export interface ParseOptions {
  maxKeys?: number;
  decodeURIComponent?: (text: string) => string;
}
export interface StringifyOptions {
  encodeURIComponent?: (text: string) => string;
}

function hexValue(code: number | undefined): number {
  if (code === undefined) {
    return -1;
  }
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

function pushUtf8(bytes: number[], text: string): void {
  const encoded = new TextEncoder().encode(text);
  for (let i = 0; i < encoded.length; i++) {
    bytes.push(encoded[i]);
  }
}

/**
 * `decodeURIComponent(text)`, or `undefined` where it throws a URIError: an escape that is not
 * two hex digits, or escaped bytes that are not UTF-8. Unescaped characters never complete or
 * continue an escaped sequence, so validating all bytes at once is the same check.
 */
function decodeComponent(text: string): string | undefined {
  const bytes: number[] = [];
  let start = 0;
  let i = 0;
  while (i < text.length) {
    if (text.codePointAt(i) !== 37) {
      i++;
      continue;
    }
    const high = hexValue(text.codePointAt(i + 1));
    const low = hexValue(text.codePointAt(i + 2));
    if (high < 0 || low < 0) {
      return undefined;
    }
    pushUtf8(bytes, text.slice(start, i));
    bytes.push(high * 16 + low);
    i += 3;
    start = i;
  }
  pushUtf8(bytes, text.slice(start));
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(new Uint8Array(bytes));
  } catch {
    return undefined;
  }
}

/** Node writes each UTF-16 unit as its low byte, so a character outside the BMP gives two. */
export function unescapeBuffer(s: string, decodeSpaces?: boolean): Buffer {
  const bytes: number[] = [];
  let index = 0;
  while (index < s.length) {
    const code = s.codePointAt(index);
    if (code === undefined) {
      break;
    }
    if (code === 43 && decodeSpaces) {
      bytes.push(32);
      index++;
      continue;
    }
    if (code === 37 && index + 2 < s.length) {
      const high = hexValue(s.codePointAt(index + 1));
      const low = hexValue(s.codePointAt(index + 2));
      if (high >= 0 && low >= 0) {
        bytes.push(high * 16 + low);
        index += 3;
        continue;
      }
    }
    if (code > 0xffff) {
      bytes.push((0xd800 + ((code - 0x10000) >> 10)) & 255);
      bytes.push((0xdc00 + ((code - 0x10000) & 1023)) & 255);
    } else {
      bytes.push(code & 255);
    }
    index++;
  }
  return Buffer.from(bytes);
}

export function unescape(s: string, decodeSpaces?: boolean): string {
  const decoded = decodeComponent(s);
  return decoded === undefined ? unescapeBuffer(s, decodeSpaces).toString() : decoded;
}

/** `encodeURIComponent`, whose unreserved characters are Node's. */
export function escape(str: any): string {
  return encodeURIComponent(typeof str === "object" ? String(str) : "" + str);
}

function stringifyPrimitive(value: any): string {
  if (typeof value === "string") {
    return value;
  }
  if (typeof value === "number" && isFinite(value)) {
    return "" + value;
  }
  if (typeof value === "bigint") {
    return "" + value;
  }
  if (typeof value === "boolean") {
    return value ? "true" : "false";
  }
  return "";
}

/** `escape`, or the custom `encodeURIComponent`, called without a receiver as Node calls it. */
function encodeValue(value: any, encode: any): string {
  const text = stringifyPrimitive(value);
  return encode === undefined ? escape(text) : encode(text);
}

/** The function an option names, read once per call as Node reads it, or `undefined`. */
function codec(options: any, name: string): any {
  return options && typeof options[name] === "function" ? options[name] : undefined;
}

export function stringify(obj: any, sep?: any, eq?: any, options?: any): string {
  // A positive test, so the solver drops the body for a primitive `obj`.
  if (typeof obj === "object" && obj !== null) {
    return fields(obj, sep ? sep : "&", eq ? eq : "=", codec(options, "encodeURIComponent"));
  }
  return "";
}

function fields(obj: any, separator: any, equals: any, encode: any): string {
  let text = "";
  for (const key of Object.keys(obj)) {
    const value = obj[key];
    const prefix = encodeValue(key, encode) + equals;
    if (Array.isArray(value)) {
      if (value.length === 0) {
        continue;
      }
      if (text) {
        text += separator;
      }
      for (let j = 0; j < value.length; j++) {
        if (j) {
          text += separator;
        }
        text += prefix + encodeValue(value[j], encode);
      }
    } else {
      if (text) {
        text += separator;
      }
      text += prefix + encodeValue(value, encode);
    }
  }
  return text;
}

function codePoints(text: string): number[] {
  const codes: number[] = [];
  for (let i = 0; i < text.length; i++) {
    const code = text.codePointAt(i);
    if (code !== undefined) {
      codes.push(code);
    }
  }
  return codes;
}

/** `unescape`, or the custom `decodeURIComponent`, falling back to `unescape` where it throws. */
function decodeText(text: string, decode: any): string {
  if (decode === undefined) {
    return unescape(text);
  }
  try {
    return decode(text);
  } catch {
    return unescape(text, true);
  }
}

function add(
  result: Map<string, string[]>,
  key: string,
  value: string,
  keyEncoded: boolean,
  valueEncoded: boolean,
  decode: any,
): void {
  const name = key.length > 0 && keyEncoded ? decodeText(key, decode) : key;
  const decoded = value.length > 0 && valueEncoded ? decodeText(value, decode) : value;
  const values = result.get(name);
  if (values === undefined) {
    result.set(name, [decoded]);
  } else {
    values.push(decoded);
  }
}

/** The values of each key in order of first appearance. */
function pairs(qs: string, sepCodes: number[], eqCodes: number[], options: any): Map<string, string[]> {
  const result = new Map<string, string[]>();
  // A non-positive `maxKeys` means no limit; the count is checked for exactly 0.
  let remaining = 1000;
  if (options && typeof options.maxKeys === "number") {
    // Node reads the option twice more; ToNumber stands in for its later numeric conversions.
    remaining = options.maxKeys > 0 ? Number(options.maxKeys) : -1;
  }
  const decode = codec(options, "decodeURIComponent");
  const custom = decode !== undefined;
  const plus = custom ? "%20" : " ";
  let lastPos = 0;
  let sepIdx = 0;
  let eqIdx = 0;
  let key = "";
  let value = "";
  let keyEncoded = custom;
  let valueEncoded = custom;
  let encodeCheck = 0;
  for (let i = 0; i < qs.length; i++) {
    const code = qs.codePointAt(i);
    if (code === sepCodes[sepIdx]) {
      sepIdx++;
      if (sepIdx === sepCodes.length) {
        const end = i - sepIdx + 1;
        if (eqIdx < eqCodes.length) {
          if (lastPos < end) {
            key += qs.slice(lastPos, end);
          } else if (key.length === 0) {
            remaining--;
            if (remaining === 0) {
              return result;
            }
            lastPos = i + 1;
            sepIdx = 0;
            eqIdx = 0;
            continue;
          }
        } else if (lastPos < end) {
          value += qs.slice(lastPos, end);
        }
        add(result, key, value, keyEncoded, valueEncoded, decode);
        remaining--;
        if (remaining === 0) {
          return result;
        }
        keyEncoded = custom;
        valueEncoded = custom;
        key = "";
        value = "";
        encodeCheck = 0;
        lastPos = i + 1;
        sepIdx = 0;
        eqIdx = 0;
      }
      continue;
    }
    sepIdx = 0;
    if (eqIdx < eqCodes.length) {
      if (code === eqCodes[eqIdx]) {
        eqIdx++;
        if (eqIdx === eqCodes.length) {
          const end = i - eqIdx + 1;
          if (lastPos < end) {
            key += qs.slice(lastPos, end);
          }
          encodeCheck = 0;
          lastPos = i + 1;
        }
        continue;
      }
      eqIdx = 0;
      if (!keyEncoded) {
        if (code === 37) {
          encodeCheck = 1;
          continue;
        }
        if (encodeCheck > 0) {
          if (hexValue(code) >= 0) {
            encodeCheck++;
            if (encodeCheck === 3) {
              keyEncoded = true;
            }
            continue;
          }
          encodeCheck = 0;
        }
      }
      if (code === 43) {
        if (lastPos < i) {
          key += qs.slice(lastPos, i);
        }
        key += plus;
        lastPos = i + 1;
        continue;
      }
    }
    if (code === 43) {
      if (lastPos < i) {
        value += qs.slice(lastPos, i);
      }
      value += plus;
      lastPos = i + 1;
    } else if (!valueEncoded) {
      if (code === 37) {
        encodeCheck = 1;
      } else if (encodeCheck > 0) {
        if (hexValue(code) >= 0) {
          encodeCheck++;
          if (encodeCheck === 3) {
            valueEncoded = true;
          }
        } else {
          encodeCheck = 0;
        }
      }
    }
  }
  if (lastPos < qs.length) {
    if (eqIdx < eqCodes.length) {
      key += qs.slice(lastPos);
    } else if (sepIdx < sepCodes.length) {
      value += qs.slice(lastPos);
    }
  } else if (eqIdx === 0 && key.length === 0) {
    return result;
  }
  add(result, key, value, keyEncoded, valueEncoded, decode);
  return result;
}

/** An object without a prototype: each key holds its value, or its values when repeated. */
export function parse(qs: any, sep?: any, eq?: any, options?: any): any {
  const obj: any = Object.create(null);
  if (typeof qs !== "string" || qs.length === 0) {
    return obj;
  }
  // Node's test for its default scanner reads these options. When it passes, they hold no
  // setting and are not read again.
  const settings =
    (sep === undefined || sep === "&") &&
    (eq === undefined || eq === "=") &&
    (!options || (options.maxKeys === undefined && options.decodeURIComponent === undefined))
      ? undefined
      : options;
  const sepCodes = sep ? codePoints(String(sep)) : [38];
  const eqCodes = eq ? codePoints(String(eq)) : [61];
  for (const [key, values] of pairs(qs, sepCodes, eqCodes, settings)) {
    if (values.length === 1) {
      obj[key] = values[0];
    } else {
      obj[key] = values;
    }
  }
  return obj;
}

export { parse as decode, stringify as encode };

/** The module object of `import querystring from "node:querystring"`. */
export default {
  parse,
  decode: parse,
  stringify,
  encode: stringify,
  escape,
  unescape,
  unescapeBuffer,
};
