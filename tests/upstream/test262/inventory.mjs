// node inventory.mjs [--accept-regressions] REPORT...
import { appendFileSync, readFileSync, writeFileSync } from "node:fs"
import { parseArgs } from "node:util"
import { casesOf, compare, inventoryOf, merge, sizesOf } from "./ratchet.mjs"

const { values: options, positionals: reports } = parseArgs({ allowPositionals: true, options: { "accept-regressions": { type: "boolean", default: false } } })
const file = name => new URL(`inventory/${name}`, import.meta.url)
const read = path => JSON.parse(readFileSync(path, "utf8"))

const run = merge(reports.map(read))
const before = read(file("index.json")), known = casesOf(read(file("known_failures.json")))
const { gained, regressed } = compare(known, run)
const after = inventoryOf(run, options["accept-regressions"] ? undefined : known)
for (const [name, text] of Object.entries(after)) writeFileSync(file(name), text)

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
const passed = run.judged.filter(({ outcome }) => outcome === "pass")
const sizes = sizesOf(run)
const [header, ...areas] = after["areas.csv"].trimEnd().split("\n")
const table = [
  `${header},compiled,wasm_bytes`,
  header.replaceAll(/\w+/g, "---") + ",---,---",
  ...areas.map(row => [row, ...Object.values(sizes.get(row.split(",")[0]))].join(",")),
].map(row => `| ${row.replaceAll(",", " | ")} |`)
const summary = [
  "## Test262",
  "",
  `**${passed.length} of ${run.judged.length} cases pass**, ${gained.length} gained, ${regressed.length} regressed.`,
  `Test262 \`${run.test262_pinned.slice(0, 9)}\` as strict code, judged against Node.js ${run.node_runtime} with frozen intrinsics.`,
  ...(run.node_runtime === before.node_runtime ? [] : [`The inventory was made with Node.js ${before.node_runtime}, which may apply other cases.`]),
  "",
  ...table,
  ...list("Regressed", regressed, ({ case: path, outcome, reason }) => `- \`${path}\` ${outcome}: ${reason}`),
  ...list("Gained", gained, ({ case: path }) => `- \`${path}\``),
  ...list("Passed with another diagnostic", passed.filter(({ reason }) => reason), ({ case: path, reason }) => `- \`${path}\` ${reason}`),
].join("\n")
console.log(summary)
if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, summary + "\n")
if (process.env.GITHUB_OUTPUT) appendFileSync(process.env.GITHUB_OUTPUT, `gained=${gained.length}\nregressed=${regressed.length}\n`)
process.exitCode = Number(regressed.length > 0 && !options["accept-regressions"])
