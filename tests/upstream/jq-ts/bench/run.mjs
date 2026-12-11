import { execFileSync } from "node:child_process"
import { mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { readWave, waveString } from "../wave.mjs"

const [drivers, source, revision] = process.argv.slice(2)
const fixtures = JSON.parse(readFileSync(join(source, "test/fixtures/jq-compat.json"), "utf8"))
const corpus = JSON.stringify(fixtures.map(({expr, input}) => ({expr, input})))
const samples = 7
const flags = ["-C", "cache=n", "-S", "p3=y"]
const wasm = join(drivers, "bench.wasm")
const output = "artifacts/bench-jq-ts"
const work = mkdtempSync(join(tmpdir(), "bench-jq-ts-"))
const precompiled = join(work, "bench.cwasm")
const options = {encoding: "utf8", timeout: 120_000, env: {...process.env, TZ: "UTC", LC_ALL: "C"}}
const engines = ["Native jq", "jq-ts / Node", "jq-ts / Wasmtime"]

function execute(engine, warm) {
  const count = warm ? samples : 0
  let command, args
  switch (engine) {
    case "Native jq":
      command = join(drivers, "native")
      args = [corpus, String(count)]
      break
    case "jq-ts / Node":
      command = process.execPath
      args = [join(drivers, "js/node.cjs"), corpus, String(count)]
      break
    case "jq-ts / Wasmtime":
      command = "wasmtime"
      args = ["run", ...flags, ...(warm ? ["--allow-precompiled"] : []),
        "--invoke", `bench(${waveString(corpus)}, ${count})`, warm ? precompiled : wasm]
      break
  }
  const start = performance.now()
  const stdout = execFileSync(command, args, options)
  const elapsed = performance.now() - start
  const report = JSON.parse(engine === "jq-ts / Wasmtime" ? readWave(stdout.trim()) : stdout)
  return {...report, elapsed}
}

function verify({results, counts, times}, reference, warm) {
  if (results.length !== fixtures.length) throw new Error(`Received ${results.length} fixture results`)
  let count = 0
  const mismatches = []
  for (const [i, fixture] of fixtures.entries()) {
    const values = results[i]
    if (Array.isArray(values)) count += 1 + values.length
    if ((fixture.expectError ? values !== null : !Array.isArray(values))
        || (reference && !isDeepStrictEqual(values, reference[i]))) {
      mismatches.push(fixture.name)
    }
  }
  if (mismatches.length) throw new Error(`Mismatching fixtures: ${mismatches.join(", ")}`)
  if (warm && (times.length !== samples || !times.every(t => Number.isFinite(t) && t > 0)
      || counts.length !== samples || !counts.every(value => value === count))) {
    throw new Error("Incomplete warm pass or inconsistent output count")
  }
}

function median(values) {
  return values.toSorted((a, b) => a - b)[Math.floor(values.length / 2)]
}

const report = {
  revision, fixtures: fixtures.length, filters: new Set(fixtures.map(f => f.expr)).size,
  expected_errors: fixtures.filter(f => f.expectError).length, node: process.version,
  jq: execFileSync("jq", ["--version"], options).trim(),
  wasmtime: execFileSync("wasmtime", ["--version"], options).trim(),
  component_bytes: statSync(wasm).size, results: [],
}
mkdirSync(output, {recursive: true})
try {
  execFileSync("wasmtime", ["compile", ...flags, wasm, "-o", precompiled], options)
  report.precompiled_bytes = statSync(precompiled).size
  let reference
  for (const mode of ["cold", "warm"]) {
    const warm = mode === "warm"
    for (const engine of engines) {
      const row = {mode, engine, samples_ms: []}
      report.results.push(row)
      try {
        for (let i = 0; i < (warm ? 1 : samples); i++) {
          const result = execute(engine, warm)
          // Native jq's first cold pass supplies the ordered stream for each fixture.
          if (engine === "Native jq" && !warm && i === 0) reference = result.results
          if (!reference) throw new Error("Native jq oracle unavailable")
          verify(result, reference, warm)
          row.samples_ms.push(...(warm ? result.times : [result.elapsed]))
        }
        row.median_ms = median(row.samples_ms)
      } catch (error) {
        row.error = error.message.split("\n")[0].slice(0, 1000)
        if (error.stderr) row.error = String(error.stderr).trim().slice(-1000) || row.error
        process.exitCode = 1
      }
    }
  }
} finally {
  rmSync(work, {recursive: true, force: true})
  writeFileSync(join(output, "report.json"), JSON.stringify(report, null, 2) + "\n")
  const lines = ["## jq-ts upstream benchmark", "",
    `${report.fixtures} fixtures · ${report.filters} filters · ${report.expected_errors} expected errors. Medians of ${samples} corpus passes.`, "",
    "| Mode | Native jq (ms) | jq-ts / Node (ms) | jq-ts / Wasmtime (ms) |",
    "| --- | ---: | ---: | ---: |"]
  for (const mode of ["warm", "cold"]) {
    const cells = engines.map(engine => {
      const row = report.results.find(r => r.mode === mode && r.engine === engine)
      return row?.median_ms?.toFixed(2) ?? "failed"
    })
    lines.push(`| ${mode} | ${cells.join(" | ")} |`)
  }
  lines.push("", `Wasm component: **${report.component_bytes} bytes**. Wasmtime precompiled image: **${report.precompiled_bytes ?? "unavailable"} bytes**.`, "",
    "Warm measures in-process evaluation of prepared filters. Cold measures one fresh process from launch to exit, including per-fixture filter compilation and Wasmtime JIT compilation.", "")
  for (const row of report.results.filter(r => r.error)) lines.push(`- ${row.mode} / ${row.engine}: ${row.error}`)
  const summary = lines.join("\n") + "\n"
  writeFileSync(join(output, "summary.md"), summary)
  process.stdout.write(summary)
}
