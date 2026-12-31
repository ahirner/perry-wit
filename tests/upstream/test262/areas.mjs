/** The first pattern that matches the path of a case names its area. */
const AREAS = [
  ["ecma.harness", /^harness\//],
  ["ecma.annex_b", /^annexB\//],
  ["ecma.intl", /^intl402\//],
  ["ecma.staging", /^staging\//],
  ["ecma.dispose", /\/(using|await-using|(Async)?DisposableStack|SuppressedError)\//],
  ["ecma.destructuring", /\/(dstr|destructuring)\//],
  ["ecma.functions", /^built-ins\/Function\/prototype\//],
  ["ecma.eval", /\/(eval-code|eval|Function|GeneratorFunction|AsyncFunction|AsyncGeneratorFunction|ShadowRealm)\//],
  ["ecma.module", /\/(module-code|import|export|dynamic-import|import\.meta|AbstractModuleSource)\//],
  ["ecma.class", /\/(class|super|new\.target)\//],
  ["ecma.iteration", /\/(for-of|for-await-of|for-in|generators|async-generator|yield|Iterator|\w*Generator\w*|\w*IteratorPrototype)\//],
  ["ecma.promise", /\/(Promise|await|async-function|async-arrow-function)\//],
  ["ecma.functions", /\/(function|arrow-function|call|new|return|tail-call|arguments-object|function-code|rest-parameters|ThrowTypeError)\//],
  ["ecma.variables", /\/(let|const|variable|block-scope|global-code|identifier-resolution)\//],
  ["ecma.control_flow", /^language\/statements\//],
  ["ecma.object", /^built-ins\/Object\/|^language\/expressions\/(object|property-accessors|optional-chaining|delete|in|member-expression|this)\/|\/computed-property-names\//],
  ["ecma.operators", /^language\/expressions\//],
  ["ecma.syntax", /^language\//],
  ["ecma.array", /^built-ins\/Array\//],
  ["ecma.typed_array", /^built-ins\/(TypedArray|TypedArrayConstructors|Uint8Array)\//],
  ["ecma.array_buffer", /^built-ins\/(ArrayBuffer|SharedArrayBuffer|Atomics)\//],
  ["ecma.dataview", /^built-ins\/DataView\//],
  ["ecma.collection", /^built-ins\/(Map|Set|WeakMap|WeakSet)\//],
  ["ecma.weak_reference", /^built-ins\/(WeakRef|FinalizationRegistry)\//],
  ["ecma.string", /^built-ins\/String\//],
  ["ecma.regexp", /^built-ins\/RegExp\//],
  ["ecma.symbol", /^built-ins\/Symbol\//],
  ["ecma.number", /^built-ins\/(Number|Boolean|parseInt|parseFloat|isNaN|isFinite|NaN|Infinity)\//],
  ["ecma.bigint", /^built-ins\/BigInt\//],
  ["ecma.math", /^built-ins\/Math\//],
  ["ecma.json", /^built-ins\/JSON\//],
  ["ecma.date", /^built-ins\/Date\//],
  ["ecma.temporal", /^built-ins\/Temporal\//],
  ["ecma.error", /^built-ins\/(\w*Error|NativeErrors)\//],
  ["ecma.reflection", /^built-ins\/(Proxy|Reflect)\//],
  ["ecma.global", /^built-ins\/(global|undefined|(en|de)codeURI(Component)?)\//],
]

export function area(path) {
  const match = AREAS.find(([, pattern]) => pattern.test(path))
  if (!match) throw new Error(`No area for ${path}`)
  return match[0]
}
