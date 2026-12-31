import { posix } from "node:path"
import { area } from "./areas.mjs"

const OUTCOMES = ["pass", "compile_fail", "runtime_fail", "missed_error", "timeout"]
const percent = (part, whole) => Number((100 * part / whole).toFixed(1))
const sorted = map => Object.fromEntries([...map].sort(([a], [b]) => (a < b ? -1 : 1)))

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

export const knownFailures = inventory => new Set(Object.values(inventory.known_failures)
  .flatMap(directories => Object.entries(directories))
  .flatMap(([directory, names]) => names.map(name => `${directory}/${name}`)))

export function compare(inventory, run) {
  const known = knownFailures(inventory)
  const gained = run.judged.filter(({ case: path, outcome }) => outcome === "pass" && known.has(path))
  const regressed = run.judged.filter(({ case: path, outcome }) => outcome !== "pass" && !known.has(path))
  return { gained, regressed }
}

/** The inventory of a run. It leaves out failures that are not in `known`, if that is given. */
export function inventoryOf(run, known) {
  const counts = new Map(), directories = new Map()
  for (const { case: path, outcome } of run.judged) {
    const name = area(path)
    const count = counts.getOrInsertComputed(name, () => Object.fromEntries(OUTCOMES.map(outcome => [outcome, 0])))
    count[outcome]++
    if (outcome !== "pass" && (known?.has(path) ?? true)) {
      directories.getOrInsertComputed(name, () => new Map()).getOrInsertComputed(posix.dirname(path), () => []).push(posix.basename(path))
    }
  }
  const pass = run.judged.filter(({ outcome }) => outcome === "pass").length
  return {
    test262_pinned: run.test262_pinned,
    node_runtime: run.node_runtime,
    judged: run.judged.length,
    pass,
    pass_pct: percent(pass, run.judged.length),
    not_applicable: run.not_applicable,
    areas: sorted([...counts].map(([name, count]) => {
      const judged = Object.values(count).reduce((sum, value) => sum + value)
      return [name, { judged, pass: count.pass, pass_pct: percent(count.pass, judged), ...count }]
    })),
    known_failures: sorted([...directories].map(([name, paths]) => [name, sorted(paths)])),
  }
}

/** JSON with one line per area and one per failing case, so that a change reads as a list. */
export function format(inventory) {
  const { areas, known_failures, ...totals } = inventory
  const line = ([name, count]) => `  ${JSON.stringify(name)}: ${JSON.stringify(count).replaceAll(",", ", ").replaceAll(":", ": ")}`
  const head = JSON.stringify(totals, null, 1).slice(0, -2)
  return `${head},\n "areas": {\n${Object.entries(areas).map(line).join(",\n")}\n },\n "known_failures": ${JSON.stringify(known_failures, null, 1).replaceAll("\n", "\n ")}\n}\n`
}
