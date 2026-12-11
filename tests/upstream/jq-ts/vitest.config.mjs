import { fileURLToPath } from "node:url"

const here = path => fileURLToPath(new URL(path, import.meta.url))
export default {
  root: process.env.JQ_TEST_SOURCE,
  plugins: [{
    name: "jq-ts-wasm",
    enforce: "pre",
    resolveId(specifier, importer) {
      if (importer?.includes("/test/") && /^\.\.\/src(?:\/|$)/.test(specifier)) {
        return here("./bindings.mjs")
      }
    },
  }],
  test: { cache: false, setupFiles: [here("./after.mjs")], testTimeout: 60000 },
}
