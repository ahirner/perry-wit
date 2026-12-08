// The `Reflect` functions other than `apply`, `construct` and `ownKeys`, which a free
// `Reflect.<name>` in a program reads from this module; those three stay native calls. Each
// checks its target as Node does, then runs the internal method: natively where the runtime
// implements it (`Reflect.defineProperty`, `Reflect.deleteProperty` and
// `Reflect.setPrototypeOf` are the native operations here), and as the specification's
// OrdinaryGet and OrdinarySet where the walk calls guest getters and setters.
//
// Parameters are `unknown`, which this compiler types as a dynamic value, so each function has
// one instance whatever its callers pass. Nothing runs at the top level.

import { isUint8Array } from "node:util/types";
import { descriptor, propertyKey } from "perry:runtime";

function isObject(value: unknown): boolean {
  return (typeof value === "object" && value !== null) || typeof value === "function";
}

/** Node's TypeError for a `target` of `Reflect.<method>` that is not an object. */
function check(target: unknown, method: string): void {
  if (!isObject(target)) {
    throw new TypeError("Reflect." + method + " called on non-object");
  }
}

/**
 * Whether `key` names an element of the byte view `holder` or none: a canonical numeric
 * string, whose [[Get]] and [[Set]] never reach the prototype. A DataView has no elements.
 */
function numericKey(holder: unknown, key: unknown): boolean {
  return isUint8Array(holder) && typeof key === "string" && (key === "-0" || "" + +key === key);
}

export function get(target: unknown, key: unknown, receiver: unknown = undefined): any {
  check(target, "get");
  const name: any = propertyKey(key);
  if (arguments.length < 3) {
    return target[name];
  }
  let holder: any = target;
  while (holder !== null) {
    if (numericKey(holder, name)) {
      return holder[name];
    }
    const own: any = Object.getOwnPropertyDescriptor(holder, name);
    if (own !== undefined) {
      if ("value" in own) {
        return own.value;
      }
      const getter: any = own.get;
      return getter === undefined ? undefined : Reflect.apply(getter, receiver, []);
    }
    holder = Object.getPrototypeOf(holder);
  }
  return undefined;
}

export function set(target: unknown, key: unknown, value: unknown, receiver: unknown = undefined): boolean {
  check(target, "set");
  const name: any = propertyKey(key);
  const self: any = arguments.length < 4 ? target : receiver;
  let holder: any = target;
  let own: any = undefined;
  while (holder !== null) {
    // A byte view's [[Set]] writes its own element, converting the value, and ignores an index
    // it lacks; for another receiver only an element it has continues as an own data property.
    const indexed = numericKey(holder, name);
    if (indexed && holder === self) {
      holder[name] = value;
      return true;
    }
    own = Object.getOwnPropertyDescriptor(holder, name);
    if (own !== undefined) break;
    if (indexed) return true;
    holder = Object.getPrototypeOf(holder);
  }
  if (own !== undefined && !("value" in own)) {
    const setter: any = own.set;
    if (setter === undefined) {
      return false;
    }
    Reflect.apply(setter, self, [value]);
    return true;
  }
  if ((own !== undefined && !own.writable) || !isObject(self)) {
    return false;
  }
  const existing: any = Object.getOwnPropertyDescriptor(self, name);
  if (existing === undefined) {
    return Reflect.defineProperty(self, name, { value: value, writable: true, enumerable: true, configurable: true });
  }
  if (!("value" in existing) || !existing.writable) {
    return false;
  }
  return Reflect.defineProperty(self, name, { value: value });
}

export function has(target: unknown, key: unknown): boolean {
  check(target, "has");
  return propertyKey(key) in target;
}

export function deleteProperty(target: unknown, key: unknown): boolean {
  check(target, "deleteProperty");
  return Reflect.deleteProperty(target, propertyKey(key));
}

export function defineProperty(target: unknown, key: unknown, attributes: unknown): boolean {
  check(target, "defineProperty");
  return Reflect.defineProperty(target, propertyKey(key), descriptor(attributes));
}

export function getOwnPropertyDescriptor(target: unknown, key: unknown): any {
  check(target, "getOwnPropertyDescriptor");
  return Object.getOwnPropertyDescriptor(target, propertyKey(key));
}

export function getPrototypeOf(target: unknown): any {
  check(target, "getPrototypeOf");
  return Object.getPrototypeOf(target);
}

export function setPrototypeOf(target: unknown, prototype: unknown): boolean {
  check(target, "setPrototypeOf");
  return Reflect.setPrototypeOf(target, prototype);
}

export function isExtensible(target: unknown): boolean {
  check(target, "isExtensible");
  return Object.isExtensible(target);
}

export function preventExtensions(target: unknown): boolean {
  check(target, "preventExtensions");
  Object.preventExtensions(target);
  return true;
}
