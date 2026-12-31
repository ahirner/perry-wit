import { $init, generate } from "@bytecodealliance/jco-transpile/component"
import * as cli from "@bytecodealliance/preview3-shim/cli"
import * as clocks from "@bytecodealliance/preview3-shim/clocks"
import * as filesystem from "@bytecodealliance/preview3-shim/filesystem"
import * as random from "@bytecodealliance/preview3-shim/random"
import * as sockets from "@bytecodealliance/preview3-shim/sockets"
import { readableByteStreamFromReader } from "@bytecodealliance/preview3-shim/stream"
import { readFileSync } from "node:fs"
import { parentPort } from "node:worker_threads"

const camel = name => name.replace(/-([a-z])/g, (_, letter) => letter.toUpperCase())

class Output {
  text = ""
  #decoder = new TextDecoder()
  writeViaStream = async reader => {
    for await (const bytes of readableByteStreamFromReader(reader, { name: "output" })) this.text += this.#decoder.decode(bytes, { stream: true })
    return { tag: "ok", val: undefined }
  }
}

async function run(file) {
  const stdout = new Output(), stderr = new Output()
  const hosts = { "wasi:cli": { ...cli, stdout, stderr }, "wasi:clocks": clocks, "wasi:filesystem": filesystem, "wasi:random": random, "wasi:sockets": sockets }
  const generated = generate(readFileSync(file), { name: "component", instantiation: { tag: "async" }, noTypescript: true, noNodejsCompat: true, base64Cutoff: 0 })
  const files = new Map(generated.files)
  const imports = Object.fromEntries(generated.imports.map(name => {
    const [host, member] = name.split("@")[0].split("/")
    return [name, hosts[host][camel(member)]]
  }))
  const { instantiate } = await import(`data:text/javascript;base64,${Buffer.from(files.get("component.js")).toString("base64")}`)
  const instance = await instantiate(path => WebAssembly.compile(files.get(path)), imports)
  const command = Object.values(instance).find(value => typeof value?.run === "function")
  const error = await command.run().then(() => null, error => String(error?.message ?? error))
  return { stdout: stdout.text, error: error && (stderr.text.trim() || error) }
}

await $init
parentPort.on("message", async file => parentPort.postMessage(await run(file)))
