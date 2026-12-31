import { copyFileSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs"
import { dirname, join } from "node:path"

const HOST = "function print(value) { console.log(String(value)); }"

const isCase = path => path.endsWith(".js") && !path.includes("_FIXTURE")

function metadata(source) {
  const text = /\/\*---([\s\S]*?)---\*\//.exec(source)?.[1] ?? ""
  const list = key => (new RegExp(`^${key}:\\s*(\\[[^\\]]*\\]|(?:\\n[ \\t]+-.*)+)`, "m").exec(text)?.[1] ?? "").match(/[\w./-]*\w/g) ?? []
  const negative = /^negative:\s*\n((?:[ \t]+.*\n?)+)/m.exec(text)?.[1]
  return {
    flags: new Set(list("flags")),
    includes: list("includes"),
    negative: negative && { phase: /phase:\s*(\w+)/.exec(negative)[1], type: /type:\s*(\w+)/.exec(negative)[1] },
  }
}

/** Test262 without the programs that only sloppy code can be. */
export class Suite {
  #tests
  #harness = new Map()

  constructor(checkout) {
    this.#tests = join(checkout, "test")
    this.include = name => this.#harness.getOrInsertComputed(name, () => readFileSync(join(checkout, "harness", name), "utf8"))
    this.files = readdirSync(this.#tests, { recursive: true, withFileTypes: true })
      .filter(entry => entry.isFile())
      .map(entry => join(entry.parentPath, entry.name).slice(this.#tests.length + 1))
      .sort()
    this.cases = this.files.filter(isCase)
  }

  /** Cases import fixtures and themselves by relative paths, so `work` repeats the directories of the suite. */
  prepare(work) {
    writeFileSync(join(work, "package.json"), '{"type":"module"}')
    for (const path of this.cases) mkdirSync(dirname(join(work, path)), { recursive: true })
    for (const path of this.files.filter(path => !isCase(path))) copyFileSync(join(this.#tests, path), join(work, path))
  }

  /** Writes the program of a case and tells how to judge it, or null if strict code cannot run it. */
  program(path, work) {
    const source = readFileSync(join(this.#tests, path), "utf8")
    const { flags, includes, negative } = metadata(source)
    const module = flags.has("module"), raw = flags.has("raw"), async = flags.has("async")
    if (flags.has("noStrict") || (raw && !module)) return null
    const harness = ["assert.js", "sta.js", ...(async ? ["doneprintHandle.js"] : []), ...includes]
    const file = join(work, path)
    writeFileSync(file, raw ? source : ['"use strict";', HOST, ...harness.map(this.include), source].join("\n"))
    return { file, module, async, negative }
  }
}
