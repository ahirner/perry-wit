// node inventory.mjs [--accept-regressions] REPORT...
import { appendFileSync, existsSync, readFileSync, writeFileSync } from "node:fs"
import { parseArgs } from "node:util"
import { compare, format, inventoryOf, knownFailures, merge } from "./ratchet.mjs"

const { values: options, positionals: reports } = parseArgs({ allowPositionals: true, options: { "accept-regressions": { type: "boolean", default: false } } })
const FILE = new URL("inventory.json", import.meta.url)
const read = path => JSON.parse(readFileSync(path, "utf8"))

const run = merge(reports.map(read))
const before = existsSync(FILE) ? read(FILE) : inventoryOf(run, new Set())
const { gained, regressed } = compare(before, run)
const after = inventoryOf(run, options["accept-regressions"] ? undefined : knownFailures(before))
writeFileSync(FILE, format(after))

const SHOWN = 500
const list = (title, cases, line) => cases.length === 0 ? [] : [
  "",
  `<details><summary>${title}: ${cases.length}</summary>`,
  "",
  ...cases.slice(0, SHOWN).map(line),
  ...(cases.length > SHOWN ? [`- and ${cases.length - SHOWN} more`] : []),
  "",
  "</details>",
]
const change = (now, then) => now === then || then === undefined ? "" : ` (${now > then ? "+" : ""}${now - then})`
const summary = [
  "## Test262",
  "",
  `**${after.pass} of ${after.judged} cases pass (${after.pass_pct}%)**, ${gained.length} gained, ${regressed.length} regressed.`,
  `Test262 \`${after.test262_pinned.slice(0, 9)}\` as strict code, judged against Node.js ${after.node_runtime} with frozen intrinsics.`,
  ...(after.node_runtime === before.node_runtime ? [] : [`The inventory was made with Node.js ${before.node_runtime}, which may apply other cases.`]),
  "",
  "| Area | Judged | Pass | | Other diagnostic | Rejected | Wrong at run time | Missed error | Timeout |",
  "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ...Object.entries(after.areas).map(([name, count]) =>
    `| \`${name}\` | ${count.judged} | ${count.pass}${change(count.pass, before.areas[name]?.pass)} | ${count.pass_pct}% | ${count.mismatch} | ${count.compile_fail} | ${count.runtime_fail} | ${count.missed_error} | ${count.timeout} |`),
  ...list("Regressed", regressed, ({ case: path, outcome, reason }) => `- \`${path}\` ${outcome}: ${reason}`),
  ...list("Gained", gained, ({ case: path }) => `- \`${path}\``),
  ...list("Passed with another diagnostic", run.judged.filter(({ outcome, reason }) => outcome === "pass" && reason), ({ case: path, reason }) => `- \`${path}\` ${reason}`),
].join("\n")
console.log(summary)
if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, summary + "\n")
if (process.env.GITHUB_OUTPUT) appendFileSync(process.env.GITHUB_OUTPUT, `gained=${gained.length}\nregressed=${regressed.length}\n`)
process.exitCode = Number(regressed.length > 0 && !options["accept-regressions"])
