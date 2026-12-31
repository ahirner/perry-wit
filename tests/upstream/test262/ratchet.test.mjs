import assert from "node:assert/strict"
import test from "node:test"
import { casesOf, compare, inventoryOf, merge } from "./ratchet.mjs"

const report = (shard, outcomes) => ({
  test262_pinned: "revision",
  node_runtime: "v26",
  shard,
  not_applicable: 1,
  judged: Object.entries(outcomes).map(([path, outcome]) => ({ case: path, outcome, reason: "" })),
})
const failuresOf = inventory => casesOf(JSON.parse(inventory["known_failures.json"]))
const [map, from, abs] = ["built-ins/Array/prototype/map/a.js", "built-ins/Array/from/b.js", "built-ins/Math/abs/c.js"]

test("a run drops gained cases from the inventory and never adds a regression to it", () => {
  const first = merge([report("0/1", { [map]: "compile_fail", [from]: "timeout", [abs]: "pass" })])
  const known = failuresOf(inventoryOf(first))
  assert.deepEqual(known, new Set([map, from]))

  const second = merge([report("1/2", { [abs]: "runtime_fail" }), report("0/2", { [map]: "pass", [from]: "compile_fail" })])
  const { gained, regressed } = compare(known, second)
  assert.deepEqual([gained, regressed].map(cases => cases.map(({ case: path }) => path)), [[map], [abs]])
  assert.deepEqual(failuresOf(inventoryOf(second, known)), new Set([from]))
})

test("a run without all of its shards is no run", () => {
  assert.throws(() => merge([report("0/2", { [abs]: "pass" })]), /Expected 2 shards, got 1/)
})
