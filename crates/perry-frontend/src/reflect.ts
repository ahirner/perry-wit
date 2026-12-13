// Native calls within this module receive a packed argument list.
// The dynamic signatures share one body across callers.

import { argumentList, constructArguments, descriptor, isObject, ordinaryGet, ordinarySet, propertyKey } from "perry:runtime";

/** Node's TypeError for a `target` of `Reflect.<method>` that is not an object. */
function check(target: unknown, method: string): void {
  if (!isObject(target)) {
    throw new TypeError("Reflect." + method + " called on non-object");
  }
}

export function apply(target: unknown, receiver: unknown, list: unknown): any {
  return Reflect.apply(target, receiver, argumentList(target, list));
}

export function construct(target: unknown, list: unknown, newTarget: unknown = undefined): any {
  const requested = arguments.length < 3 ? target : newTarget;
  return Reflect.construct(target, constructArguments(target, list, requested), requested);
}

export function get(target: unknown, key: unknown, receiver: unknown = undefined): any {
  check(target, "get");
  return ordinaryGet(target, propertyKey(key), arguments.length < 3 ? target : receiver);
}

export function set(target: unknown, key: unknown, value: unknown, receiver: unknown = undefined): boolean {
  check(target, "set");
  return ordinarySet(target, key, value, arguments.length < 4 ? target : receiver);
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
