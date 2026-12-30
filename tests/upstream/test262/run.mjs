// node tests/upstream/test262/run.mjs CHECKOUT [--known-failures] [--shard I/N] [--jobs N] [PATH PREFIX...]
import { execFile } from "node:child_process"
import { mkdtempSync, readFileSync, readdirSync, rmSync, symlinkSync, writeFileSync } from "node:fs"
import { availableParallelism, tmpdir } from "node:os"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import { parseArgs, promisify } from "node:util"

const { values: options, positionals: [suite, ...prefixes] } = parseArgs({
  allowPositionals: true,
  options: {
    shard: { type: "string", default: "0/1" },
    "known-failures": { type: "boolean", default: false },
    jobs: { type: "string", default: String(availableParallelism()) },
  },
})
if (!suite) throw new Error("Supply a tc39/test262 checkout")
const checkout = resolve(suite)
const here = path => fileURLToPath(new URL(path, import.meta.url))
const compiler = process.env.PERRY_WIT || "perry-wit"
const wasmtime = process.env.WASMTIME || "wasmtime"
const lines = path => readFileSync(path, "utf8").split("\n").filter(Boolean)
const harness = readFileSync(here("harness.js"), "utf8")
const include = name => readFileSync(join(checkout, "harness", name), "utf8")
const run = (program, args, cwd) => promisify(execFile)(program, args, { cwd, timeout: 60_000 })
  .then(result => ({ code: 0, ...result }), error => error)

const COMPILE_ERRORS = {
  parse: /error\[parse-error\]/,
  resolution: /error\[(unresolved-module|unknown-export|ambiguous-export|cyclic-import|parse-error)\]/,
}

function metadata(source) {
  const text = /\/\*---([\s\S]*?)---\*\//.exec(source)?.[1] ?? ""
  const list = key => (new RegExp(`^${key}:\\s*(\\[[^\\]]*\\]|(?:\\n[ \\t]+-.*)+)`, "m").exec(text)?.[1] ?? "").match(/[\w./-]*\w/g) ?? []
  const negative = /^negative:\s*\n((?:[ \t]+.*\n?)+)/m.exec(text)?.[1]
  return {
    flags: list("flags"),
    includes: list("includes"),
    phase: /phase:\s*(\w+)/.exec(negative)?.[1],
    type: /type:\s*(\w+)/.exec(negative)?.[1],
  }
}

async function failure(path) {
  const file = join(checkout, "test", path)
  const source = readFileSync(file, "utf8")
  const { flags, includes, phase, type } = metadata(source)
  const work = mkdtempSync(join(tmpdir(), "perry-test262-"))
  try {
    if (flags.includes("module") || /(?:from|import)\s*\(?\s*['"]\./.test(source)) {
      for (const name of readdirSync(dirname(file))) if (name !== "case.js") symlinkSync(join(dirname(file), name), join(work, name))
    }
    writeFileSync(join(work, "case.js"), flags.includes("raw") ? source : [
      flags.includes("onlyStrict") ? '"use strict";' : "",
      harness,
      ...[...(flags.includes("async") ? ["doneprintHandle.js"] : []), ...includes].map(include),
      source,
    ].join("\n"))
    const built = await run(compiler, ["--wit", here("."), "-o", "case.wasm", "case.js"], work)
    if (built.code !== 0) return COMPILE_ERRORS[phase]?.test(built.stderr) ? null : built.killed ? "compiler timeout" : built.stderr
    if (phase in COMPILE_ERRORS) return `compiled despite a ${phase} error`
    const ran = await run(wasmtime, ["run", "-C", "cache=n", "-O", "opt-level=0", "-S", "p3=y", "-W", "component-model-async=y", "-W", "fuel=100000000000", "case.wasm"], work)
    if (phase === "runtime") return ran.code !== 0 && ran.stderr.includes(`Uncaught ${type}:`) ? null : `expected ${type}`
    if (ran.code !== 0) return ran.killed ? "timeout" : ran.stderr
    return flags.includes("async") && !ran.stdout.includes("Test262:AsyncTestComplete") ? ran.stdout : null
  } finally {
    rmSync(work, { recursive: true, force: true })
  }
}

const parents = path => [...path.matchAll(/\//g)].map(({ index }) => path.slice(0, index + 1))
const cases = readdirSync(join(checkout, "test"), { recursive: true })
  .filter(path => path.endsWith(".js") && !path.includes("_FIXTURE")).sort()
const known = new Set(lines(here("failing.txt")))
const failing = new Set(cases.filter(path => known.has(path) || parents(path).some(directory => known.has(directory))))

function collapse(paths) {
  const mixed = new Set(cases.filter(path => !paths.has(path)).flatMap(parents))
  return [...new Set([...paths].map(path => parents(path).find(directory => !mixed.has(directory)) ?? path))].sort()
}

const [shard, shards] = options.shard.split("/").map(Number)
const selected = cases
  .filter(path => failing.has(path) === options["known-failures"])
  .filter(path => prefixes.length === 0 || prefixes.some(prefix => path.startsWith(prefix)))
  .filter((_, index) => index % shards === shard)
const lost = []
let passed = 0
const queue = selected.values()
await Promise.all(Array.from({ length: Number(options.jobs) }, async () => {
  for (const path of queue) {
    const reason = await failure(path)
    if (reason === null) {
      passed++
      if (failing.delete(path)) console.log(`gained ${path}`)
    } else if (!failing.has(path)) lost.push(`${path}: ${reason.trim().split("\n")[0]}`)
  }
}))
console.log(`${passed} of ${selected.length} selected cases pass`)
for (const line of lost.sort()) console.error(`lost ${line}`)
process.exitCode = Number(lost.length > 0)
if (options["known-failures"]) writeFileSync(here("failing.txt"), collapse(failing).join("\n") + "\n")
