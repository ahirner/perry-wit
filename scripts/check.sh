#!/usr/bin/env bash
# scripts/check.sh [proofs|mutants|suites|upstream|test262]...
# Runs the named stages, or all except test262, which takes one machine hours.
set -euo pipefail
cd "$(dirname "$0")/.."

checkout() {
  local path=target/upstream/$1 repository=$2 revision=$3
  if [[ $(git -C "$path" rev-parse HEAD 2>/dev/null) != "$revision" ]]; then
    git init -q "$path"
    git -C "$path" fetch -q --depth 1 "https://github.com/$repository" "$revision"
    git -C "$path" checkout -q FETCH_HEAD
  fi
}

release_compiler() {
  if [[ -z ${PERRY_WIT:-} ]]; then
    PERRY_WIT=$(nix build --no-link --print-out-paths .#perry-wit-release)/bin/perry-wit
  fi
  export PERRY_WIT
}

proofs() {
  nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
}

mutants() {
  nix shell --inputs-from . .#verus nixpkgs#{cargo,rustc,cargo-mutants,python3} -c \
    python3 scripts/mutate.py
}

suites() {
  nix develop -c bash -euo pipefail <<'SUITES'
    cargo fetch --manifest-path runtime/Cargo.toml --locked
    runtime=(--manifest-path runtime/Cargo.toml --target-dir runtime/target --locked)
    cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
    cargo clippy "${runtime[@]}" --workspace --all-targets --all-features -- -D warnings
    cargo test --workspace --locked --no-fail-fast
    cargo run --locked -p perry-conformance -- check
    cargo test "${runtime[@]}" --workspace
    cargo test "${runtime[@]}" -p perry-runtime --all-features
SUITES
}

upstream() {
  release_compiler
  checkout jq-ts gabrielbryk/jq-ts 7399c2a2eb357cbe2a048479373c5e45761c96a0
  nix shell --inputs-from . .#wasmtime nixpkgs#nodejs_26 nixpkgs#pnpm 'nixpkgs#jq^bin' -c bash -euo pipefail <<'UPSTREAM'
    pnpm --dir target/upstream/jq-ts install --frozen-lockfile --ignore-scripts
    node tests/upstream/jq-ts/run.mjs target/upstream/jq-ts --maxWorkers=3
    npm ci --prefix tests/upstream/zod --ignore-scripts --no-audit --no-fund
    node --frozen-intrinsics tests/upstream/zod/run.mjs
UPSTREAM
}

test262() {
  release_compiler
  checkout test262 tc39/test262 6eace5bb56f720c62bfdbd0c20dc11d9739e4deb
  nix shell --inputs-from . .#wasmtime nixpkgs#nodejs_26 -c bash -euo pipefail <<'TEST262'
    run=(node tests/upstream/test262/run.mjs target/upstream/test262 --shard "${SHARD:-0/1}")
    status=0
    "${run[@]}" || status=$?
    "${run[@]}" --known-failures
    exit "$status"
TEST262
}

if (( $# == 0 )); then set -- proofs mutants suites upstream; fi
for stage; do "$stage"; done
