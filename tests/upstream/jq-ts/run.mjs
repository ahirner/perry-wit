// node tests/upstream/jq-ts/run.mjs /path/to/jq-ts [vitest arguments]
import { execFileSync } from "node:child_process"
import { copyFileSync, mkdtempSync, realpathSync, rmSync, symlinkSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { fileURLToPath } from "node:url"
import assert from "node:assert/strict"

const [checkout, ...filters] = process.argv.slice(2)
if (!checkout) throw new Error("Supply a jq-ts checkout with its Vitest dependencies installed")
const source = realpathSync(checkout)
const compiler = process.env.PERRY_WIT || "perry-wit"
const wasmtime = process.env.WASMTIME || "wasmtime"
const here = path => fileURLToPath(new URL(path, import.meta.url))
const work = mkdtempSync(join(tmpdir(), "perry-jq-ts-"))
const compile = name => {
  copyFileSync(here(name + ".ts"), join(work, name + ".ts"))
  const output = join(work, name + ".wasm")
  execFileSync(compiler, [join(work, name + ".ts"), "--wit", here("."), "--world", "probe", "-o", output], {stdio: "inherit"})
  return output
}

try {
  symlinkSync(source, join(work, "jq-ts"))
  const modules = realpathSync(process.env.JQ_TEST_MODULES || join(source, "node_modules"))
  symlinkSync(modules, join(work, "node_modules"))
  const example = compile("example")
  const result = execFileSync(wasmtime, ["run", "-S", "p3=y", "--invoke", 'run("map(. + 1)")', example], {encoding: "utf8"})
  assert.equal(result.trim(), '"[[2,3,4]]"')
  const component = join(work, "driver.cwasm")
  execFileSync(wasmtime, ["compile", "-S", "p3=y", compile("driver"), "-o", component], {stdio: "inherit"})
  execFileSync(process.env.JQ_BIN || "jq", ["--version"], {stdio: "inherit"})
  for (const file of ["vitest.config.mjs", "bindings.mjs", "after.mjs", "wave.mjs"]) {
    copyFileSync(here(file), join(work, file))
  }
  execFileSync(process.execPath, [
    join(modules, "vitest/vitest.mjs"), "run", "--configLoader", "native",
    "--config", join(work, "vitest.config.mjs"), ...filters,
  ], {
    env: {...process.env, TZ: "UTC", JQ_TEST_SOURCE: source, JQ_TEST_COMPONENT: component},
    stdio: "inherit",
  })
} finally {
  rmSync(work, {recursive: true, force: true})
}
