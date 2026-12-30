class Test262Error extends Error {
  constructor(message?: any) {
    super(message === undefined ? "" : String(message));
    this.name = "Test262Error";
  }
  static thrower(message?: any) {
    throw new Test262Error(message);
  }
}
function $DONOTEVALUATE() {
  throw new Test262Error("This statement should not be evaluated.");
}
function print(message: any) {
  console.log(message);
}
function isNegativeZero(value: any): boolean {
  return value === 0 && 1 / value === -Infinity;
}
function isPrimitive(value: any): boolean {
  return !value || (typeof value !== "object" && typeof value !== "function");
}
function formatIdentityFreeValue(value: any): any {
  if (typeof value === "string") return JSON.stringify(value);
  if (typeof value === "bigint") return String(value) + "n";
  if (isNegativeZero(value)) return "-0";
  return isPrimitive(value) && typeof value !== "symbol" ? String(value) : undefined;
}
function compareArray(a: any, b: any): boolean {
  if (b.length !== a.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (!assert._isSameValue(b[i], a[i])) return false;
  }
  return true;
}
compareArray.format = function (list: any): string {
  const parts: string[] = [];
  for (let i = 0; i < list.length; i++) parts.push(String(list[i]));
  return "[" + parts.join(", ") + "]";
};
function failAssertion(message: any, reason: string): never {
  throw new Test262Error(message === undefined ? reason : String(message) + " " + reason);
}
function assert(value: any, message?: any) {
  if (value !== true) failAssertion(message, "Expected true");
}
assert._isSameValue = function (a: any, b: any): boolean {
  return a === b ? a !== 0 || 1 / a === 1 / b : a !== a && b !== b;
};
assert._formatIdentityFreeValue = formatIdentityFreeValue;
assert._toString = function (value: any): string {
  try {
    return formatIdentityFreeValue(value) || String(value);
  } catch {
    return "[object Object]";
  }
};
assert.sameValue = function (actual: any, expected: any, message?: any) {
  if (!assert._isSameValue(actual, expected)) failAssertion(message, "Expected " + assert._toString(expected) + " but got " + assert._toString(actual));
};
assert.notSameValue = function (actual: any, unexpected: any, message?: any) {
  if (assert._isSameValue(actual, unexpected)) failAssertion(message, "Expected a value other than " + assert._toString(actual));
};
assert.throws = function (expected: any, run: any, message?: any) {
  if (typeof run !== "function") failAssertion(message, "Expected a function");
  const name = String(expected.name);
  try {
    run();
  } catch (thrown: any) {
    if (typeof thrown !== "object" || thrown === null) failAssertion(message, "Expected a " + name + " but a primitive value was thrown");
    if (thrown.name !== name) failAssertion(message, "Expected a " + name + " but got a " + String(thrown.name));
    return;
  }
  failAssertion(message, "Expected a " + name + " but nothing was thrown");
};
assert.compareArray = function (actual: any, expected: any, message?: any) {
  if (isPrimitive(actual) || isPrimitive(expected)) failAssertion(message, "Expected two lists");
  if (!compareArray(actual, expected)) failAssertion(message, "Expected " + compareArray.format(expected) + " but got " + compareArray.format(actual));
};
