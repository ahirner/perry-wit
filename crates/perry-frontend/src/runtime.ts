// Operations whose ECMAScript definitions call guest functions: getters, `toJSON`, `toString`
// and `valueOf` methods, and JSON.stringify replacers. Once a program has a function value,
// generated code calls the exported functions with dynamic values wherever it would run these
// operations; the Rust runtime cannot call guest code.
//
// In this module, `String`, `Number`, `JSON.stringify`, `Object.defineProperty`,
// `Object.defineProperties`, `Object.create` and `Object.assign` are the native operations,
// which call no guest code. Every function takes an `any` parameter and nothing runs at the top
// level, so a program that does not call this module compiles none of it.

/** A new plain object. An `any`-annotated `{}` keeps its static type; an `any` return converts it. */
function plainObject(): any {
  return {};
}

/** Whether `value` is an object, as ECMAScript's Type(value) is Object. */
function isObject(value: any): boolean {
  return (typeof value === "object" && value !== null) || typeof value === "function";
}

/**
 * ToPrimitive of `value` with `hint`: "default", "number" or "string". A string hint, as the
 * module's own calls pass, shares their instance of `primitive`.
 */
export function toPrimitive(value: any, hint: any): any {
  return primitive(value, String(hint), []);
}

/** ToPrimitive, while the arrays of `joining` are being joined. */
function primitive(value: any, hint: any, joining: any[]): any {
  if (!isObject(value)) {
    return value;
  }
  const date = value instanceof Date;
  const string = hint === "string" || (hint === "default" && date);
  for (let i = 0; i < 2; i++) {
    const name = (i === 0) === string ? "toString" : "valueOf";
    const method: any = value[name];
    if (typeof method === "function") {
      const result: any =
        method === Array.prototype.toString ? arrayString(value, joining) : method.call(value);
      if (!isObject(result)) {
        return result;
      }
    } else if (method === undefined && date && name === "valueOf") {
      // Date.prototype.valueOf: the prototypes here lack it.
      return Number(value);
    }
  }
  throw new TypeError("Cannot convert object to primitive value");
}

/** Array.prototype.toString of `value`, which calls its `join` method. */
function arrayString(value: any, joining: any[]): any {
  const join: any = value.join;
  if (join === Array.prototype.join) {
    return joined(value, undefined, joining);
  }
  return typeof join === "function" ? join.call(value) : Object.prototype.toString.call(value);
}

/** Array.prototype.join of `array` with `separator`. */
export function join(array: any, separator: any): string {
  return joined(array, separator, []);
}

/** Array.prototype.join. An array that `joining` holds, a cycle, joins to the empty string. */
function joined(array: any, separator: any, joining: any[]): string {
  if (joining.indexOf(array) >= 0) {
    return "";
  }
  const text = separator === undefined ? "," : String(primitive(separator, "string", joining));
  joining.push(array);
  const length: number = array.length;
  let result = "";
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += text;
    }
    const element: any = array[i];
    if (element !== undefined && element !== null) {
      result += String(primitive(element, "string", joining));
    }
  }
  joining.pop();
  return result;
}

/** ToPropertyKey of `key`. */
function propertyKey(key: any): any {
  const value: any = primitive(key, "string", []);
  return typeof value === "symbol" ? value : String(value);
}

/**
 * The fields of `attributes` that ToPropertyDescriptor reads, in its order, as a plain object.
 * A getter or setter that is not a function ends the reading, as Node's check does there; the
 * native definition then raises the same error.
 */
function descriptor(attributes: any): any {
  if (!isObject(attributes)) {
    return attributes;
  }
  const fields: any = plainObject();
  if ("enumerable" in attributes) {
    fields.enumerable = !!attributes.enumerable;
  }
  if ("configurable" in attributes) {
    fields.configurable = !!attributes.configurable;
  }
  if ("value" in attributes) {
    fields.value = attributes.value;
  }
  if ("writable" in attributes) {
    fields.writable = !!attributes.writable;
  }
  if ("get" in attributes) {
    const get: any = attributes.get;
    fields.get = get;
    if (get !== undefined && typeof get !== "function") {
      return fields;
    }
  }
  if ("set" in attributes) {
    fields.set = attributes.set;
  }
  return fields;
}

/** Object.defineProperty. */
export function defineProperty(target: any, key: any, attributes: any): any {
  if (!isObject(target)) {
    return Object.defineProperty(target, key, attributes);
  }
  const name: any = propertyKey(key);
  return Object.defineProperty(target, name, descriptor(attributes));
}

/**
 * Object.defineProperties. Every descriptor is read and checked, on a new dynamic object,
 * before the first definition.
 */
export function defineProperties(target: any, properties: any): any {
  if (!isObject(target) || properties === undefined || properties === null) {
    return Object.defineProperties(target, properties);
  }
  const keys: any = Object.keys(properties);
  const fields: any[] = [];
  for (let i = 0; i < keys.length; i++) {
    const read: any = descriptor(properties[keys[i]]);
    Object.defineProperty(plainObject(), keys[i], read);
    fields.push(read);
  }
  for (let i = 0; i < keys.length; i++) {
    Object.defineProperty(target, keys[i], fields[i]);
  }
  return target;
}

/** Object.create. */
export function create(prototype: any, properties: any): any {
  const object: any = Object.create(prototype);
  return properties === undefined ? object : defineProperties(object, properties);
}

/**
 * Object.assign of `sources`, an array: each enumerable own property, symbols after strings,
 * read through its getter and written through the target's setter.
 */
export function assign(target: any, sources: any): any {
  if (target === undefined || target === null) {
    return Object.assign(target);
  }
  for (let i = 0; i < sources.length; i++) {
    const source: any = sources[i];
    if (isObject(source)) {
      const keys: any = Reflect.ownKeys(source);
      for (let k = 0; k < keys.length; k++) {
        const key: any = keys[k];
        if (Object.prototype.propertyIsEnumerable.call(source, key)) {
          target[key] = source[key];
        }
      }
    } else {
      // A primitive's own properties are data properties.
      Object.assign(target, source);
    }
  }
  return target;
}

/**
 * JSON.stringify of `value` with `replacer`, a function or a property list. This module calls
 * the getters, `toJSON` methods and the replacer in Node's order and writes objects and arrays;
 * the native serializer writes primitives and dates.
 */
export function stringify(value: any, replacer: any): string | undefined {
  const holder: any = plainObject();
  holder[""] = value;
  const keys: any = typeof replacer === "function" ? undefined : propertyList(replacer);
  return serialized(holder, "", value, replacer, keys, []);
}

/** The property list of a replacer array: its strings and numbers as strings, once each. */
function propertyList(replacer: any): any {
  if (!Array.isArray(replacer)) {
    return undefined;
  }
  const keys: string[] = [];
  const length: number = replacer.length;
  for (let i = 0; i < length; i++) {
    const item: any = replacer[i];
    if (typeof item === "string" || typeof item === "number") {
      const key = String(item);
      if (keys.indexOf(key) < 0) {
        keys.push(key);
      }
    }
  }
  return keys;
}

/**
 * SerializeJSONProperty of member `key` of `holder`, whose value is `value`: its JSON text, or
 * undefined for a member that is left out. `open` holds the objects being serialized; as in the
 * native serializer, more than 128 of them raise the cycle error.
 */
function serialized(
  holder: any,
  key: any,
  value: any,
  replacer: any,
  keys: any,
  open: any[],
): string | undefined {
  if (isObject(value)) {
    const toJSON: any = value.toJSON;
    if (typeof toJSON === "function") {
      value = toJSON.call(value, key);
    }
  }
  if (typeof replacer === "function") {
    value = replacer.call(holder, key, value);
  }
  if (value === undefined || typeof value === "function" || typeof value === "symbol") {
    return undefined;
  }
  if (!isObject(value) || value instanceof Date) {
    return JSON.stringify(value);
  }
  if (open.length === 128) {
    throw new TypeError("Converting circular structure to JSON");
  }
  open.push(value);
  const parts: string[] = [];
  let text: string;
  if (Array.isArray(value)) {
    const length: number = value.length;
    for (let i = 0; i < length; i++) {
      const member = serialized(value, String(i), value[i], replacer, keys, open);
      parts.push(member === undefined ? "null" : member);
    }
    text = "[" + parts.join(",") + "]";
  } else {
    const names: any = keys === undefined ? Object.keys(value) : keys;
    for (let i = 0; i < names.length; i++) {
      const name: any = names[i];
      const member = serialized(value, name, value[name], replacer, keys, open);
      if (member !== undefined) {
        parts.push(JSON.stringify(name) + ":" + member);
      }
    }
    text = "{" + parts.join(",") + "}";
  }
  open.pop();
  return text;
}
