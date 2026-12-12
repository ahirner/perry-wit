# perry-wit

**Perry-WIT** compiles a static subset of TypeScript ahead-of-time into WebAssembly components targeting **WASI 0.3 (Preview 3)**.

Rather than embedding a JavaScript engine or in-Wasm interpreter (such as QuickJS or SpiderMonkey), Perry-WIT lowers TypeScript through
[Perry](https://www.perryts.com) HIR and typed SSA MIR built on [pliron](https://github.com/pliron-org/pliron) directly to native WebAssembly instructions, linking only the `#![no_std]` runtime and standard-library functions a program reaches.
An integer `add` export compiles to 100 bytes, and a string `trim` export stays under 6 KiB.

- **Dual-mode authoring**: Write CLI commands with top-level `await`, export typed functions, resource classes, or HTTP handlers, or combine both in one module whose top-level code initializes state once before any export runs.
- **Node-compatible**: Standard TypeScript modules run directly under Node.js, and property-based differential contracts (`perry-conformance`) compare their behavior in Node.js and Wasmtime.
- **WIT-refined numbers**: Specialize `u8`–`s64` parameters and in-range arithmetic to native `i32` and `i64` instructions via forward range and backward bitwidth analysis while preserving IEEE 754 `f64` semantics for unconstrained `number` values.
- **Tiered memory reclamation**: Persist module-level state across calls while reclaiming temporaries through SROA, bounded activation frames, and per-call task regions or precise safe-point collection.
- **Callback-driven concurrency**: Lower `async` functions to stackless state machines so `await`, guest-settled promises, timers, streams, and Promise combinators suspend directly on WASI 0.3 callbacks.
- **Toolchain-free embedding**: Compile from in-memory buffers via `perry_wit::api` or the standalone WASI 0.2 compiler component (`perry-wit.wasm`), or from Node.js and browsers via the `perry-wit` npm package, without an external Rust or LLVM toolchain.

[Homepage](https://ahirner.github.io/perry-wit/) · [Handbook](https://ahirner.github.io/perry-wit/docs/) · [Playground](https://ahirner.github.io/perry-wit/play/) · [Rust API](https://ahirner.github.io/perry-wit/rust/perry_wit/api/index.html) · [Architecture](ARCHITECTURE.md)

## Quickstart

A WIT world declares the exports. `kebab-case` WIT names map to `camelCase` TypeScript functions:

```wit check=quickstart
package example:filter@0.1.0;

world auth-filter {
  export verify-token: func(header: string) -> result<string, string>;
}
```

```ts check=quickstart
export function verifyToken(header: string): string {
  if (!header.startsWith("Bearer ")) {
    throw new Error("missing bearer prefix");
  }
  return header.slice(7).trim();
}
```

```sh
perry-wit gen-types --wit wit --world auth-filter --entry src/index.ts -o .perry/types
perry-wit src/index.ts --wit wit --world auth-filter -o dist/auth.wasm
wasmtime run -C cache=n -S p3=y -W component-model-async=y --invoke 'verify-token("Bearer tok_live_98a")' dist/auth.wasm
```

The handbook's Authoring chapter covers commands, HTTP handlers and the project template.

## Development

Enter the pinned development shell with `direnv allow` or `nix develop`.
It provides Rust, Node.js, TypeScript, Wasmtime and `wasm-tools`, sets `WASI_WIT_PATH` to the WASI 0.3 packages, and shares runtime builds through `PERRY_RUNTIME_TARGET_DIR`.

```sh
cargo fetch --manifest-path runtime/Cargo.toml --locked    # once: runtime builds run offline
cargo test --workspace                                     # compiler tests; edited runtime modules rebuild
cargo test -p perry-mir                                    # one compiler crate, without runtime modules or Wasmtime
cargo test --test integration stream                       # integration tests matching a name
cargo test --manifest-path runtime/Cargo.toml --workspace  # runtime unit tests
cargo run -p perry-conformance -- check --select node.fs   # conformance contracts with an ID prefix
cargo test --test benchmark -- --ignored                   # sizes, fuel and memory against tests/benchmark.json
nix flake check   # rustfmt (both workspaces), WASI WIT, CLI, Wasm compiler, npm package, site, SDK sync, template and example runs
```

Benchmark sizes exclude custom sections such as debug names. Initialization fuel includes explicit data copying, with Wasmtime's platform-specific copy-on-write initialization disabled. When a change moves benchmark numbers on purpose, run the benchmark with `PERRY_EXPECT_BENCH=1` and commit the rewritten `tests/benchmark.json` together with the change.
CI additionally runs the collectible runtime tests (`--all-features`), Clippy for both workspaces and all conformance contracts.

### Flake outputs

```sh
nix build .#perry-wit           # compiler CLI
nix build .#npm-package         # perry-wit npm tarball
nix build .#site                # homepage, handbook and playground
nix build .#template-component  # starter template component
nix build .#example-merge-task  # reference component
```

### Upstream benchmarks

Compare Node and Wasmtime on Perry’s `compare.sh --full` suite and its separate `benchmarks/privargs/effect.ts` Schema driver from the revision pinned in `Cargo.lock`. Nix bundles the driver and a smaller `effect/Equivalence` workload against the same pinned npm package.
Both Effect drivers compile to WASI components. The runner compares their output with Node and checks the expected counts on every sample.
`artifacts/bench-perry/` contains a correctness and performance table, peak memory measurements, and per-workload diagnostics.

```sh
nix run .#bench-perry
nix run .#bench-perry -- --only effect effect-equivalence
```

Run the jq-ts compatibility corpus on Linux or macOS with `nix run .#bench-jq-ts`. To measure an existing release binary, use `nix shell .#bench-jq-ts -c bench-jq-ts /absolute/path/to/perry-wit`, as CI does. Each engine processes the same fixtures in source order. The warm row measures prepared filters in a live process, using a precompiled component in Wasmtime. The cold row measures fresh process wall time, including per-fixture filter compilation and Wasmtime JIT compilation. `artifacts/bench-jq-ts/` contains the six medians, individual samples, and byte sizes of the portable component and Wasmtime image. The macOS summary identifies native libjq timezone-offset differences and checks both jq-ts engines against the Linux reference for those fixtures.

## Contributing

Human and AI contributors are welcome: “Act always so as to increase the number of choices” — [Heinz von Foerster](https://de.wikipedia.org/wiki/Heinz_von_Foerster).

Register every new capability contract, input domain and boundary diagnostic in `perry-conformance`.

Releases: (1) Push a `release/X.Y.Z` branch from the latest `main`. (2) Merge the generated PR.
(3) Check out the merged bump. (4) Run `git tag vX.Y.Z`, then `git push origin tag vX.Y.Z` to publish.
The tag workflow uploads the release assets to GitHub and publishes the same SDK tarball to npm.
Stable releases use npm's default `latest` tag and prereleases use `next`.
The npm trusted publisher is `ahirner/perry-wit`, workflow `ci.yml`, environment `npm`, with direct publishing enabled.
