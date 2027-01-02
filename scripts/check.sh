#!/usr/bin/env bash
# scripts/check.sh [model|refinement|witnesses|measure|suites|upstream]...
# Runs the named stages, or the ones that CI runs from the fastest to the slowest.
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

model() {
  nix shell --inputs-from . nixpkgs#python3 -c python3 proofs/inventory.py >/dev/null
  nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 -D warnings --crate-type lib proofs/model/verify.rs
}

refinement() {
  nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 -D warnings --crate-type lib proofs/refinement/verify.rs
}

build_validator() {
  local verus validator=$PWD/target/refinement/validate
  verus=$(nix build --no-link --print-out-paths .#verus)
  mkdir -p "$(dirname "$validator")"
  nix develop -c "$verus/bin/rust_verify" --no-cheating --rlimit 30 --edition=2024 -D warnings --compile proofs/refinement/verify.rs -o "$validator"
}

witnesses() {
  build_validator
  PERRY_VALIDATOR=$PWD/target/refinement/validate nix develop -c cargo test --locked -p perry-frontend --lib translation -- --ignored --nocapture
}

measure() {
  build_validator
  nix develop -c python3 proofs/refinement/extract/measure.py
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

if (( $# == 0 )); then set -- model refinement witnesses suites upstream; fi
for stage; do
  case "$stage" in
    model|refinement|witnesses|measure|suites|upstream) "$stage" ;;
    *) echo "Unknown check stage $stage" >&2; exit 2 ;;
  esac
done
