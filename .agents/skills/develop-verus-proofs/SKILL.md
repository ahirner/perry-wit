---
name: develop-verus-proofs
description: Develop, simplify and review Verus proofs for Perry's
  executable Rust and compiler guarantees.
---

# Develop Verus proofs

1. Trace an observable gap in `proofs/README.md` from producer to
   consumer. Record an independent oracle’s result. For new laws,
   have a separate agent withhold defects until verification.
2. Specify each decision without calling it. Derive results, changes
   and preserved facts from inputs and prior state. For example,
   predict which readers must wake before inspecting the new queue.
3. Simplify production first. Give each decision one owner. Remove
   duplicate state and traversals. Prefer types that exclude invalid
   states. Revisit the representation if proofs outgrow guarantees.
4. Prove shared laws on the Rust Cargo runs. Show that callers meet
   preconditions. Preserve guarantees and trust boundaries. Search
   pinned vstd first. Prefer type invariants, scoped broadcasts and
   shared trait contracts.
5. Bound work, including retries and misses, by distinct inputs,
   dependencies and necessary outputs. Bound space by live data.
6. Hold the law fixed and mutate the decision itself. Require the
   intended Verus diagnostic. Timeouts are inconclusive. Try bypassing
   measured accessors. Cost mutants must preserve results and fail
   only their bound. Report missed defects before revising.
7. Keep execution witnesses. A violation needs a program contradicting
   the law. Repair only when asked.
8. Delete redundant proofs and reverify. Update README levels and
   boundaries. Report production, inline proof, dedicated proof and
   test deltas, compiler costs, lost guarantees and added trust.

## Verus references

[Agent workflow](https://verus-lang.github.io/verus/guide/llmforverusproof.html) · [Debugging](https://verus-lang.github.io/verus/guide/checklist.html) · [Type invariants](https://verus-lang.github.io/verus/guide/container_bst_type_invariant.html) · [Broadcast lemmas](https://verus-lang.github.io/verus/guide/broadcast_proof.html) · [Performance](https://verus-lang.github.io/verus/guide/performance.html)

Fetch the pinned Verus source once. Both commands then support `nix --offline`.

```sh
version=$(nix eval --raw .#verus.version)
src=$(nix flake prefetch --json "https://github.com/verus-lang/verus/archive/refs/tags/release/$version.tar.gz" | jq -er .storePath)/source
```

Search `$src/vstd` for lemmas. Find guide chapters in `$src/docs/guide/src/SUMMARY.md`.
