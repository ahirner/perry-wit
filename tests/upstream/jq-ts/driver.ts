import { parse, run as evaluate, runAst, validate } from "./jq-ts/src"
import type { FilterNode } from "./jq-ts/src/ast"
import { analyzeCompatibility, checkCompatibility, compareWithJq } from "./jq-ts/src/compat"
import { executionFindings, runJqTs } from "./jq-ts/src/compat/execution"
import { visit } from "./jq-ts/src/compat/visit"
import { lex } from "./jq-ts/src/lexer"
import { compileRegex } from "./jq-ts/src/regex"
import { compareValues, valueEquals } from "./jq-ts/src/value"

const tag = "\u0001"

function decode(value: any): any {
  if (typeof value === "string" && value.startsWith(tag)) {
    const data = value.slice(2)
    switch (value.charAt(1)) {
      case "s": return data
      case "n": return Number(data)
      case "d": return new Date(Number(data))
    }
  }
  if (value !== null && typeof value === "object") {
    for (const key of Object.keys(value)) value[key] = decode(value[key])
  }
  return value
}

function encode(_key: string, value: any): any {
  if (typeof value === "string" && value.startsWith(tag)) return tag + "s" + value
  if (Object.is(value, -0)) return tag + "n-0"
  if (typeof value === "number" && !Number.isFinite(value)) return tag + "n" + String(value)
  return value
}

function serialize(value: any): string {
  return JSON.stringify(value, encode)
}

function invoke(task: any): string {
  switch (task.method) {
    case "lex": return serialize(lex(task.query))
    case "parse": return serialize(parse(task.query))
    case "validate": validate(task.ast); return "null"
    case "run": return serialize(evaluate(task.query, task.input, task.options))
    case "runAst": return serialize(runAst(task.ast, task.input, task.options))
    case "compareValues": return serialize(compareValues(task.left, task.right))
    case "valueEquals": return serialize(valueEquals(task.left, task.right))
    case "check": return serialize(checkCompatibility(task.query))
    case "analyze": return serialize(analyzeCompatibility(task.query))
    case "execution": return serialize(runJqTs(task.query, task.input, task.options))
    case "findings": return serialize(executionFindings(task.ours, task.jq, task.equivalent))
    case "compare":
      if (!task.runner) return serialize(compareWithJq(task.query, task.input, task.jq, task.options))
      return serialize(compareWithJq(task.query, task.input, (query, input) => {
        if (query !== task.query || !valueEquals(input, task.input)) throw new Error("jq runner arguments changed")
        if (task.threw) throw new Error(task.message)
        return task.jq
      }, task.options))
    case "visit": {
      const nodes: FilterNode[] = []
      visit(task.ast, node => { nodes.push(node) })
      return serialize(nodes)
    }
    case "regex": {
      const regex = compileRegex(task.pattern, task.flags)
      if (task.operation === "groups") return serialize(regex.groupNames)
      if (task.operation === "matchAll") return serialize(regex.matchAll(task.text))
      return serialize(regex.exec(task.text, task.start))
    }
  }
  throw new Error("Unknown jq-ts operation " + task.method)
}

export function run(input: string): string {
  try {
    return invoke(decode(JSON.parse(input)))
  } catch (error) {
    return "caught " + String(error)
  }
}
