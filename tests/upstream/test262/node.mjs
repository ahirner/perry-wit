import { readFileSync } from "node:fs"
import { pathToFileURL } from "node:url"
import vm from "node:vm"
import { workerData } from "node:worker_threads"

const { file, module, negative } = workerData
const early = negative && negative.phase !== "runtime"

async function run() {
  if (module) return import(pathToFileURL(file))
  const options = { filename: file, importModuleDynamically: vm.constants.USE_MAIN_CONTEXT_DEFAULT_LOADER }
  const script = new vm.Script(readFileSync(file, "utf8"), options)
  if (early) throw new Error("compiled")
  script.runInThisContext()
}

if (negative) await run().then(() => { throw new Error("completed") }, error => { if (error?.constructor?.name !== negative.type) throw error })
else await run()
