/** Node's TypeError for a `target` of `Reflect.<method>` that is not an object. */
function checkReflectTarget(target: unknown, method: string): void {
  if (!isObject(target)) {
    throw new TypeError("Reflect." + method + " called on non-object");
  }
}

export function reflectApply(target: unknown, receiver: unknown, list: unknown): any {
  return Reflect.apply(target, receiver, argumentList(target, list));
}

declare function json_is_builtin_constructor(value: unknown): boolean;
declare function json_builtin_prototype(name: string): unknown;

export function reflectConstruct(target: unknown, list: unknown, newTarget: unknown = undefined): any {
  const requested = arguments.length < 3 ? target : newTarget;
  const args = constructArguments(target, list, requested);
  const constructor = json_function_target(target);
  if (requested === target || requested === constructor || !json_is_builtin_constructor(constructor)) {
    return Reflect.construct(target, args, requested);
  }
  let prototype: unknown;
  const first = createsBeforeConversion(constructor, args[0]);
  if (first) prototype = ordinaryGet(requested, "prototype", requested);
  const result = Reflect.construct(target, args, requested);
  if (!first) prototype = ordinaryGet(requested, "prototype", requested);
  if (isObject(prototype)) json_set_prototype(result, prototype);
  return result;
}

function createsBeforeConversion(constructor: unknown, argument: unknown): boolean {
  const own = ordinaryGet(constructor, "prototype", constructor);
  if (own === json_builtin_prototype("Promise")) return typeof argument === "function";
  if (json_get_prototype(own) === json_builtin_prototype("%TypedArray%")) return isObject(argument);
  for (const name of ["ArrayBuffer", "DataView", "Date", "Number", "String", "WeakRef"]) {
    if (own === json_builtin_prototype(name)) return false;
  }
  return true;
}

export function reflectGet(target: unknown, key: unknown, receiver: unknown = undefined): any {
  checkReflectTarget(target, "get");
  return ordinaryGet(target, propertyKey(key), arguments.length < 3 ? target : receiver);
}

export function reflectSet(target: unknown, key: unknown, value: unknown, receiver: unknown = undefined): boolean {
  checkReflectTarget(target, "set");
  return ordinarySet(target, key, value, arguments.length < 4 ? target : receiver);
}

export function reflectHas(target: unknown, key: unknown): boolean {
  checkReflectTarget(target, "has");
  return propertyKey(key) in target;
}

export function reflectDeleteProperty(target: unknown, key: unknown): boolean {
  checkReflectTarget(target, "deleteProperty");
  return Reflect.deleteProperty(target, propertyKey(key));
}

export function reflectDefineProperty(target: unknown, key: unknown, attributes: unknown): boolean {
  checkReflectTarget(target, "defineProperty");
  const name: any = propertyKey(key);
  return defineOwn(target, name, descriptor(attributes), true);
}

export function reflectGetOwnPropertyDescriptor(target: unknown, key: unknown): any {
  checkReflectTarget(target, "getOwnPropertyDescriptor");
  return Object.getOwnPropertyDescriptor(target, key);
}

export function reflectGetPrototypeOf(target: unknown): any {
  checkReflectTarget(target, "getPrototypeOf");
  return Object.getPrototypeOf(target);
}

export function reflectSetPrototypeOf(target: unknown, prototype: unknown): boolean {
  checkReflectTarget(target, "setPrototypeOf");
  return Reflect.setPrototypeOf(target, prototype);
}

export function reflectIsExtensible(target: unknown): boolean {
  checkReflectTarget(target, "isExtensible");
  return Object.isExtensible(target);
}

export function reflectPreventExtensions(target: unknown): boolean {
  checkReflectTarget(target, "preventExtensions");
  Object.preventExtensions(target);
  return true;
}

export function reflectOwnKeys(target: unknown): any {
  checkReflectTarget(target, "ownKeys");
  return Reflect.ownKeys(target);
}
