# perry-wit

**Perry-WIT** compiles a static subset of TypeScript ahead-of-time into WebAssembly components targeting **WASI 0.3 (Preview 3)**.

Rather than embedding a JavaScript engine or in-Wasm interpreter (such as QuickJS or SpiderMonkey), Perry-WIT lowers TypeScript through
[Perry](https://www.perryts.com) HIR and typed SSA MIR built on [pliron](https://github.com/pliron-org/pliron) directly to native WebAssembly instructions, linking only the `#![no_std]` runtime and standard-library functions a program reaches.
An integer `add` export compiles to 100 bytes, and a string `trim` export stays under 6 KiB.

- **Dual-mode authoring**: Write CLI commands with top-level `await`, export typed functions, resource classes, or HTTP handlers, or combine both in one module whose top-level code initializes state once before any export runs.
- **Node-compatible**: Standard TypeScript modules run directly under Node.js, and property-based differential contracts (`perry-conformance`) compare their behavior in Node.js and Wasmtime.
- **Refined numbers**: Range and bitwidth analysis lowers `number` arithmetic within ±2<sup>53</sup> and `bigint` arithmetic within 64 bits to native `i32` and `i64` instructions, starting from literals, comparisons and WIT `u8`–`s64` parameters. Every other `number` stays an IEEE 754 `f64`.
- **Tiered memory reclamation**: Persist module-level state across calls while reclaiming temporaries through SROA, bounded activation frames, and per-call task regions or collection at safe points.
- **[Async execution](docs/src/semantics.md#async)** uses WASI 0.3 callbacks for timers, streams and other host operations.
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
perry-wit gen-types --entry src/index.ts -o .perry/types
perry-wit src/index.ts -o dist/auth.wasm  # reads ./wit; several worlds need --world
wasmtime run -C cache=n -S p3=y -W component-model-async=y --invoke 'verify-token("Bearer tok_live_98a")' dist/auth.wasm
```

The handbook's Authoring chapter covers commands, HTTP handlers and the project template.

## Development

Enter the pinned development shell with `direnv allow` or `nix develop`.
It provides Rust, Node.js, TypeScript, Wasmtime and `wasm-tools`, sets `WASI_WIT_PATH` to the WASI 0.3 packages, and shares runtime builds through `PERRY_RUNTIME_TARGET_DIR`.

`scripts/check.sh` runs these stages as CI does. Pass stage names to select some.

| Stage | Checks |
| :--- | :--- |
| `model` | [Structural model](proofs/model/README.md) and [Perry syntax inventory](proofs/COVERAGE.md) |
| `refinement` | Independent Verus proof of [translation validation](proofs/README.md#translation-validation) |
| `witnesses` | Validation of emitted Pliron MIR for chosen and random programs |
| `mutants` | Semantic defects in MIR, lowering and the validator |
| `suites` | Clippy, compiler and runtime tests, benchmark record and conformance contracts |
| `upstream` | jq-ts and Zod test suites against the release compiler |

Narrower commands while editing:

```sh
cargo test -p perry-mir                                    # one compiler crate, without runtime modules or Wasmtime
cargo test --test integration stream                       # integration tests matching a name
cargo run -p perry-conformance -- check --select node.fs   # conformance contracts with an ID prefix
nix flake check                                            # formatting, packages, site, template and examples
```

`PERRY_EXPECT_BENCH=1 cargo test --test benchmark` rewrites `tests/benchmark.json`. Commit it together with the change that moves the numbers on purpose. Sizes exclude custom sections such as debug names. Initialization fuel includes explicit data copying.

### Flake outputs

```sh
nix build .#perry-wit           # compiler CLI
nix build .#npm-package         # perry-wit npm tarball
nix build .#site                # homepage, handbook and playground
nix build .#template-component  # starter template component
nix build .#example-merge-task  # reference component
```

### Upstream tests

- **[Test262](https://github.com/tc39/test262)** is the official ECMAScript test suite. Its cases run as compiled components in Node.js, and their results are [compared](docs/src/conformance.md#test262) with an inventory of known failures.
- **[jq-ts](https://github.com/gabrielbryk/jq-ts)** is a jq implementation in TypeScript. Its own tests run against the library compiled to a component.
- **[Zod](https://github.com/colinhacks/zod)** validates data against schemas. Components with bundled Zod schemas must return the same results as Node.js for valid and invalid input.

### Upstream benchmarks

Compare Node and Wasmtime on Perry’s `compare.sh --full` suite, its separate `benchmarks/privargs/effect.ts` Schema driver, and a smaller `effect/Equivalence` workload.

`artifacts/bench-perry/` contains a correctness and performance table, peak memory measurements, and per-workload diagnostics.

```sh
nix run .#bench-perry
nix run .#bench-perry -- --only effect effect-equivalence
```

## Contributing

Human and AI contributors are welcome. As [Heinz von Foerster](https://de.wikipedia.org/wiki/Heinz_von_Foerster) put it, “Act always so as to increase the number of choices”.

Register every new capability contract, input domain and boundary diagnostic in `perry-conformance`.

To release a version:

1. Push a `release/X.Y.Z` branch from the latest `main`.
2. Merge the generated PR.
3. Check out the merged bump.
4. Run `git tag vX.Y.Z`, then `git push origin tag vX.Y.Z` to publish.

The tag workflow uploads the release assets to GitHub and publishes the same SDK tarball to npm. Only the npm release waits for Test262.
Stable releases use npm's default `latest` tag and prereleases use `next`.
