import { afterEach } from "vitest"

// An upstream assertion may expect a jq error. A host failure or Wasm trap must still fail it.
afterEach(() => {
  const error = globalThis.jqComponentFault
  delete globalThis.jqComponentFault
  if (error) throw error
})
