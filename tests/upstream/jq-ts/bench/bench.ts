import { parse, run, runAst, validate } from "./jq-ts/src/index.ts"
import type { FilterNode } from "./jq-ts/src/ast"
import type { Value } from "./jq-ts/src/value"

interface Fixture { expr: string; input: Value }

export function bench(corpus: string, warmSamples: number): string {
  const fixtures: Fixture[] = JSON.parse(corpus)
  const compiled: (FilterNode | null)[] = []
  if (warmSamples > 0) {
    const programs = new Map<string, FilterNode | null>()
    for (const {expr} of fixtures) {
      if (!programs.has(expr)) {
        try {
          const ast = parse(expr)
          validate(ast)
          programs.set(expr, ast)
        } catch {
          programs.set(expr, null)
        }
      }
      compiled.push(programs.get(expr) ?? null)
    }
  }

  const results: (Value[] | null)[] = []
  const times: number[] = []
  const counts: number[] = []
  // Capture ordered outputs once, then warm the exact timed path.
  const passes = warmSamples > 0 ? warmSamples + 2 : 1
  for (let pass = 0; pass < passes; pass++) {
    let count = 0
    const start = performance.now()
    for (let i = 0; i < fixtures.length; i++) {
      const fixture = fixtures[i]
      if (warmSamples > 0 && compiled[i] === null) {
        if (pass === 0) results.push(null)
        continue
      }
      try {
        const values = warmSamples > 0
          ? runAst(compiled[i]!, fixture.input)
          : run(fixture.expr, fixture.input)
        count += values.length + 1
        if (pass === 0) results.push(values)
      } catch {
        if (pass === 0) results.push(null)
      }
    }
    const elapsed = performance.now() - start
    if (pass >= 2) {
      times.push(elapsed)
      counts.push(count)
    }
  }
  return JSON.stringify({results, times, counts})
}
