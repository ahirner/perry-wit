// node --frozen-intrinsics run.mjs CHECKOUT --report FILE [--shard I/N] [--jobs N] [PATH PREFIX...]
import { execFile, execFileSync } from "node:child_process"
import { once } from "node:events"
import { mkdtempSync, rmSync, statSync, writeFileSync } from "node:fs"
import { availableParallelism, tmpdir } from "node:os"
import { join } from "node:path"
import { text } from "node:stream/consumers"
import { fileURLToPath } from "node:url"
import { parseArgs } from "node:util"
import { Worker } from "node:worker_threads"
import { Suite } from "./suite.mjs"

const { values: options, positionals: [checkout, ...prefixes] } = parseArgs({
  allowPositionals: true,
  options: {
    report: { type: "string" },
    shard: { type: "string", default: "0/1" },
    jobs: { type: "string", default: String(availableParallelism()) },
  },
})
if (!checkout || !options.report) throw new Error("Supply a tc39/test262 checkout and --report FILE")
if (!Object.isFrozen(Array.prototype)) throw new Error("Run Node.js with --frozen-intrinsics")

const COMPILER = process.env.PERRY_WIT || "perry-wit"
const WORLD = fileURLToPath(new URL(".", import.meta.url))
const SECONDS = 1000
const LIMITS = { node: 10 * SECONDS, compile: 60 * SECONDS, component: 20 * SECONDS }
const RUNS_PER_WORKER = 100
const COMPLETE = "Test262:AsyncTestComplete"
const EARLY_ERRORS = {
  parse: ["parse-error"],
  resolution: ["parse-error", "unresolved-module", "unknown-export", "ambiguous-export", "cyclic-import"],
}

const within = (limit, promise) => new Promise((settle, fail) => {
  const timer = setTimeout(settle, limit, null)
  promise.then(settle, fail).finally(() => clearTimeout(timer))
})

async function passesInNode({ file, module, async, negative }) {
  const worker = new Worker(new URL("node.mjs", import.meta.url), { workerData: { file, module, negative }, stdout: true, stderr: true })
  const output = text(worker.stdout)
  const failed = once(worker, "error").then(() => false)
  const code = await within(LIMITS.node, Promise.race([failed, once(worker, "exit").then(([code]) => code === 0)]))
  await worker.terminate()
  return code === true && (!async || (await output).includes(COMPLETE))
}

/** Either the size of the component or how the compiler rejected the program. */
const compile = (file, component) => new Promise((settle, fail) => {
  execFile(COMPILER, [file, "--wit", WORLD, "-o", component], { timeout: LIMITS.compile }, (error, _, stderr) => {
    const code = /error\[([\w-]+)\]/.exec(stderr)?.[1]
    if (error?.syscall || code === "io") fail(new Error(stderr || error.message))
    else if (error) settle({ rejected: { timeout: error.killed, code, message: stderr } })
    else settle({ wasm_bytes: statSync(component).size })
  })
})

/** Runs components one after the other and replaces a worker that hangs, crashes or has grown. */
class Runner {
  #worker = null
  #runs = 0

  async run(component) {
    this.#worker ??= new Worker(new URL("component.mjs", import.meta.url), { stderr: true })
    const worker = this.#worker
    const settled = Promise.race([
      once(worker, "message").then(([result]) => result, error => ({ stdout: "", error: String(error) })),
      once(worker, "exit").then(([code]) => ({ stdout: "", error: `the process exited with ${code}` })),
    ])
    worker.postMessage(component)
    const result = await within(LIMITS.component, settled)
    const crashed = result === null || worker.threadId === -1
    if (crashed || ++this.#runs % RUNS_PER_WORKER === 0) await this.close()
    return result
  }

  async close() {
    await this.#worker?.terminate()
    this.#worker = null
  }
}

/** The outcome of a case and its reason. A pass has a reason if the diagnostic does not match the error. */
async function judge({ async, negative }, rejected, run) {
  if (rejected?.timeout) return ["timeout", "compiler"]
  const expected = EARLY_ERRORS[negative?.phase]
  if (expected) {
    if (!rejected) return ["missed_error", `compiles despite a ${negative.type}`]
    if (!rejected.code || rejected.code === "internal") return ["compile_fail", rejected.message]
    return expected.includes(rejected.code) ? ["pass"] : ["pass", rejected.message]
  }
  if (rejected) return ["compile_fail", rejected.message]
  const ran = await run()
  if (!ran) return ["timeout", "component"]
  if (negative) return ran.error?.startsWith("Uncaught") ? ["pass"] : ["runtime_fail", ran.error ?? `completes despite a ${negative.type}`]
  if (ran.error) return ["runtime_fail", ran.error]
  return async && !ran.stdout.includes(COMPLETE) ? ["runtime_fail", ran.stdout] : ["pass"]
}

const suite = new Suite(checkout)
const [shard, shards] = options.shard.split("/").map(Number)
const selected = suite.cases
  .filter(path => prefixes.length === 0 || prefixes.some(prefix => path.startsWith(prefix)))
  .filter((_, index) => index % shards === shard)
const work = mkdtempSync(join(tmpdir(), "perry-test262-"))
const judged = []
let notApplicable = 0

async function judgeAll(queue, id) {
  const runner = new Runner(), component = join(work, `${id}.wasm`)
  for (const path of queue) {
    const program = suite.program(path, work)
    if (!program || !(await passesInNode(program))) {
      notApplicable++
      continue
    }
    const { rejected, wasm_bytes } = await compile(program.file, component)
    const [outcome, message = ""] = await judge(program, rejected, () => runner.run(component))
    const reason = message.trim().split("\n")[0].replaceAll(work, "").slice(0, 200)
    judged.push({ case: path, outcome, reason, wasm_bytes })
    if (outcome === "pass" && reason) console.error(`mismatch ${path}: ${reason}`)
  }
  await runner.close()
}

try {
  suite.prepare(work)
  const queue = selected.values()
  await Promise.all(Array.from({ length: Number(options.jobs) }, (_, id) => judgeAll(queue, id)))
} finally {
  rmSync(work, { recursive: true, force: true })
}
if (judged.length === 0) throw new Error("No case applies")
writeFileSync(options.report, JSON.stringify({
  test262_pinned: execFileSync("git", ["-C", checkout, "rev-parse", "HEAD"], { encoding: "utf8" }).trim(),
  node_runtime: process.version,
  shard: options.shard,
  not_applicable: notApplicable,
  judged,
}))
const passed = judged.filter(({ outcome }) => outcome === "pass").length
console.log(`${passed} of ${judged.length} cases pass, ${notApplicable} do not apply`)
