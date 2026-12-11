import { execFileSync } from "node:child_process"

const tag = "\u0001"
const errorClasses = new Map()
export class RuntimeError extends Error {}
export class RegexError extends Error {}
errorClasses.set("RuntimeError", RuntimeError)
errorClasses.set("RegexError", RegexError)

function encode(key, value) {
  if (this[key] instanceof Date) return tag + "d" + this[key].getTime()
  if (typeof value === "string" && value.startsWith(tag)) return tag + "s" + value
  if (Object.is(value, -0)) return tag + "n-0"
  if (typeof value === "number" && !Number.isFinite(value)) return tag + "n" + value
  return value
}

function decode(_key, value) {
  if (typeof value !== "string" || !value.startsWith(tag)) return value
  if (value[1] === "s") return value.slice(2)
  if (value[1] === "n") return Number(value.slice(2))
  throw new Error("Unrecognized scalar in component result")
}

function waveString(text) {
  return '"' + Array.from(text, ch => {
    if (ch === '"' || ch === "\\") return "\\" + ch
    const code = ch.codePointAt(0)
    return code < 32 || code === 127 ? "\\u{" + code.toString(16) + "}" : ch
  }).join("") + '"'
}

function readWave(text) {
  if (!text.startsWith('"') || !text.endsWith('"')) throw new Error("Expected WAVE string")
  const escapes = {t: "\t", n: "\n", r: "\r", '"': '"', "'": "'", "\\": "\\"}
  return text.slice(1, -1).replace(/\\(?:u\{([\da-fA-F]+)\}|(.))/gu, (_, hex, ch) => {
    if (hex) return String.fromCodePoint(parseInt(hex, 16))
    if (Object.hasOwn(escapes, ch)) return escapes[ch]
    throw new Error("Unknown WAVE escape " + ch)
  })
}

function call(method, args) {
  const request = waveString(JSON.stringify({method, ...args}, encode))
  let result
  try {
    const output = execFileSync(process.env.WASMTIME || "wasmtime", [
      "run", "--allow-precompiled", "-S", "p3=y", "--invoke",
      "run(" + request + ")", process.env.JQ_TEST_COMPONENT,
    ], {encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 30000})
    result = readWave(output.trim())
    if (!result.startsWith("caught ")) return JSON.parse(result, decode)
  } catch (error) {
    globalThis.jqComponentFault = error
    throw error
  }
  const message = result.slice(7)
  const separator = message.indexOf(": ")
  const GuestError = errorClasses.get(message.slice(0, separator))
  if (GuestError) throw new GuestError(message.slice(separator + 2))
  throw new Error(message)
}

export const parse = query => call("parse", {query})
export const lex = query => call("lex", {query})
export const validate = ast => { call("validate", {ast}) }
export const run = (query, input, options = {}) => call("run", {query, input, options})
export const runAst = (ast, input, options = {}) => call("runAst", {ast, input, options})
export const valueEquals = (left, right) => call("valueEquals", {left, right})
export const compareValues = (left, right) => call("compareValues", {left, right})
export const analyzeCompatibility = query => call("analyze", {query})
export const checkCompatibility = query => call("check", {query})
export const executionFindings = (ours, jq, equivalent) => call("findings", {ours, jq, equivalent})
export const runJqTs = (query, input, options) => call("execution", {query, input, options})
export const visit = (ast, visitor) => { call("visit", {ast}).forEach(visitor) }

export function compareWithJq(query, input, runner, options = {}) {
  const task = {query, input, options, runner: typeof runner === "function"}
  try {
    task.jq = task.runner ? runner(query, input) : runner
  } catch (error) {
    task.threw = true
    task.message = error instanceof Error ? error.message : String(error)
  }
  return call("compare", task)
}

export function compileRegex(pattern, flags = "") {
  const regex = (operation, text, start = 0) => call("regex", {pattern, flags, operation, text, start})
  return {
    groupNames: regex("groups"),
    exec: (input, start) => regex("exec", input, start),
    matchAll: input => regex("matchAll", input),
  }
}
