// Instrument a --core-only --keep-names build of the #158 bench.ts driver.
// Run the original, uninstrumented component for timing.
import assert from "node:assert/strict"
import {execFileSync} from "node:child_process"
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs"
import {tmpdir} from "node:os"
import {join} from "node:path"

const [core, fixtures] = process.argv.slice(2)
const work = mkdtempSync(join(tmpdir(), "jq-counts-"))
const wat = join(work, "bench.wat")
const wasm = join(work, "counted.wasm")

function instrument() {
  execFileSync("wasm-tools", ["print", core, "-o", wat])
  let source = readFileSync(wat, "utf8")
  const functions = new Map(Array.from(source.matchAll(/^  \(func (\$\S+).*?^  \)$/gms),
    ([body, name]) => [name, body]))
  // Count calls to Collector::allocate and Roots::collect, including direct calls from
  // other runtime helpers. The wrappers both finish by calling the shared implementation.
  function implementation(wrapper) {
    const calls = [...functions.get(wrapper).matchAll(/\bcall (\$\S+)/g)]
    const target = calls.at(-1)?.[1]
    assert.ok(target && functions.has(target) && calls.length === 2, wrapper)
    return target
  }
  const names = [...functions.keys()]
  const dispatch = names.filter(name => /__dynamic_call_\d+$/.test(name))
  const resume = names.filter(name => /__generator_resume_\d+$/.test(name))
  assert.ok(dispatch.length > 0)
  const counters = {
    allocations: [implementation("$perry_gc_alloc")],
    calls: dispatch,
    resumes: resume,
    checks: ["$perry_gc_check"],
    collections: [implementation("$perry_gc_check")],
  }
  for (const [label, targets] of Object.entries(counters)) {
    const global = "$count_" + label
    const code = `\n    global.get ${global} i32.const 1 i32.add global.set ${global}`
    for (const name of targets) {
      const body = functions.get(name)
      const header = body.match(/^[^\n]+(?:\n    \(local [^\n]+\))*/)
      assert.ok(header && body[header[0].length] === "\n", name)
      const start = header[0].length
      source = source.replace(body, () => body.slice(0, start) + code + body.slice(start))
    }
    const end = source.lastIndexOf(")")
    source = source.slice(0, end) + `  (global ${global} (export "${label}") (mut i32) i32.const 0)\n)`
  }
  writeFileSync(wat, source)
  execFileSync("wasm-tools", ["parse", wat, "-o", wasm])
  return {module: new WebAssembly.Module(readFileSync(wasm)), labels: Object.keys(counters)}
}

try {
  const {module, labels} = instrument()
  const clock = WebAssembly.Module.imports(module).find(i => i.name === "now")
  function measure(inputs) {
    const readings = []
    function now() {
      readings.push(labels.map(key => exports[key].value))
      return process.hrtime.bigint()
    }
    const {exports} = new WebAssembly.Instance(module, {[clock.module]: {now}})
    const bytes = Buffer.from(JSON.stringify(inputs))
    const ptr = exports.cabi_realloc(0, 0, 1, bytes.length)
    new Uint8Array(exports.memory.buffer, ptr, bytes.length).set(bytes)
    const result = exports.bench(ptr, bytes.length, 1)
    const [offset, length] = new Uint32Array(exports.memory.buffer, result, 2)
    const output = JSON.parse(Buffer.from(exports.memory.buffer, offset, length).toString())
    exports.cabi_post_bench(result)
    assert.equal(output.results.length, inputs.length)
    assert.equal(readings.length, 6)
    const totals = Object.fromEntries(labels.map((label, i) => [label, readings[5][i] - readings[4][i]]))
    return {...totals, dispatch: totals.calls + totals.resumes}
  }
  const corpus = JSON.parse(readFileSync(fixtures, "utf8")).map(({expr, input}) => ({expr, input}))
  assert.equal(corpus.length, 667)
  console.log(JSON.stringify({inputs: corpus.length, ...measure(corpus)}))
  for (const stages of [1, 2, 4]) {
    const expr = Array(stages).fill(".").join(" | ")
    const pipes = Array.from({length: 256}, () => ({expr, input: 7}))
    console.log(JSON.stringify({inputs: pipes.length, stages, ...measure(pipes)}))
  }
} finally {
  rmSync(work, {recursive: true, force: true})
}
