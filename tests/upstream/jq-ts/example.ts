import { run as jq } from "./jq-ts/src/index.ts"

export function run(input: string): string {
  return JSON.stringify(jq(input, [1, 2, 3]))
}
