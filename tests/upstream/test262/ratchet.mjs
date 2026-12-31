import { posix } from "node:path"
import { area } from "./areas.mjs"

const COUNTS = ["judged", "pass", "mismatch", "compile_fail", "runtime_fail", "missed_error", "timeout"]
const sorted = map => [...map].sort(([a], [b]) => (a < b ? -1 : 1))
const json = value => JSON.stringify(value, null, 2) + "\n"

/** One run from the reports of its shards. */
export function merge(reports) {
  const same = key => {
    const values = new Set(reports.map(report => report[key]))
    if (values.size !== 1) throw new Error(`The reports disagree on ${key}: ${[...values].join(", ")}`)
    return reports[0][key]
  }
  const shards = reports.map(({ shard }) => shard.split("/"))
  const expected = Number(shards[0][1])
  if (new Set(shards.map(([index]) => index)).size !== expected || shards.length !== expected) throw new Error(`Expected ${expected} shards, got ${shards.length}`)
  return {
    test262_pinned: same("test262_pinned"),
    node_runtime: same("node_runtime"),
    not_applicable: reports.reduce((sum, report) => sum + report.not_applicable, 0),
    judged: reports.flatMap(({ judged }) => judged).sort((a, b) => (a.case < b.case ? -1 : 1)),
  }
}

export const casesOf = failures => new Set(Object.values(failures)
  .flatMap(directories => Object.entries(directories))
  .flatMap(([directory, names]) => names.map(name => `${directory}/${name}`)))

export function compare(known, run) {
  const gained = run.judged.filter(({ case: path, outcome }) => outcome === "pass" && known.has(path))
  const regressed = run.judged.filter(({ case: path, outcome }) => outcome !== "pass" && !known.has(path))
  return { gained, regressed }
}

/** The number of components per area and their total size. They change with every compiler, so the inventory leaves them out. */
export function sizesOf({ judged }) {
  const sizes = new Map()
  for (const { case: path, wasm_bytes } of judged) {
    const size = sizes.getOrInsertComputed(area(path), () => ({ compiled: 0, wasm_bytes: 0 }))
    size.compiled += Number(wasm_bytes !== undefined)
    size.wasm_bytes += wasm_bytes ?? 0
  }
  return sizes
}

/** The files of the inventory of a run. They leave out failures that are not in `known`, if that is given. */
export function inventoryOf({ judged, ...run }, known) {
  const areas = new Map(), failures = new Map()
  for (const { case: path, outcome, reason } of judged) {
    const name = area(path)
    const count = areas.getOrInsertComputed(name, () => Object.fromEntries(COUNTS.map(key => [key, 0])))
    count.judged++
    count[outcome]++
    if (outcome === "pass" && reason) count.mismatch++
    if (outcome !== "pass" && (known?.has(path) ?? true)) {
      failures.getOrInsertComputed(name, () => new Map()).getOrInsertComputed(posix.dirname(path), () => []).push(posix.basename(path))
    }
  }
  const pass = judged.filter(({ outcome }) => outcome === "pass").length
  return {
    "index.json": json({ ...run, judged: judged.length, pass }),
    "areas.csv": [["area", ...COUNTS], ...sorted(areas).map(([name, count]) => [name, ...Object.values(count)])].map(row => row.join(",") + "\n").join(""),
    "known_failures.json": json(Object.fromEntries(sorted(failures).map(([name, directories]) => [name, Object.fromEntries(sorted(directories))]))),
  }
}
