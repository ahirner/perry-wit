import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { fileURLToPath, pathToFileURL } from "node:url"

const compiler = process.env.PERRY_WIT || "perry-wit"
const wasmtime = process.env.WASMTIME || "wasmtime"
const here = path => fileURLToPath(new URL(path, import.meta.url))
const work = mkdtempSync(join(tmpdir(), "perry-zod-"))
const flags = ["-S", "p3=y", "-W", "component-model-async=y"]

async function compare(name, inputs) {
  const bundle = join(work, name + ".mjs")
  const component = join(work, name + ".wasm")
  execFileSync(process.execPath, [
    here("node_modules/rolldown/bin/cli.mjs"), here(name + ".js"),
    "--format", "esm", "--platform", "browser", "--file", bundle,
  ], {stdio: "inherit"})
  execFileSync(compiler, [bundle, "--wit", here("."), "--world", "probe", "-o", component], {stdio: "inherit"})
  const {check} = await import(pathToFileURL(bundle))
  for (const input of inputs) {
    const call = "check(" + JSON.stringify(input) + ")"
    const result = execFileSync(wasmtime, ["run", ...flags, "--invoke", call, component], {encoding: "utf8"})
    assert.equal(result.trim(), "ok(" + JSON.stringify(await check(input)) + ")", name + " " + call)
  }
}

try {
  await compare("number", ["5", ""])
  await compare("object", [
    {id: 5}, {id: "guest", nickname: "am", extra: 1}, {id: 0}, {id: -2},
    {id: false}, {}, {id: 1, nickname: "nope"}, null,
  ].map(value => JSON.stringify(value)))
} finally {
  rmSync(work, {recursive: true, force: true})
}
