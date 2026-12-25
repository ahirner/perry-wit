---
name: develop-verus-proofs
description: Develop, simplify and review Verus proofs for Perry's
  executable Rust and compiler guarantees.
---

# Develop Verus proofs

[`proofs/README.md`](../../../proofs/README.md) lists every guarantee with its
level and boundary.

1. **Find the gap.** Reduce the defect to a small program whose result differs
   from Node. Read the Boundary column first and trace the fact from producer
   to consumer. *Dense arrays* verified while the frontend dropped a constant
   loop limit and boxed the whole array, because its boundary trusted the
   frontend's bounds.
2. **Simplify what obstructs a proof.** Preserve behavior. Give each decision
   one owner. Replace ambiguous state, catch-all matches and implicit panics
   with types that exclude invalid states. An inventory once kept its exports
   as a local list, wildcard marks and a cut into a second list. `Transfer`
   derives them from the keys.
3. **State the law.** Describe what must be observable without calling the
   decision or repeating its condition. *Lasting denials* names the reader
   that must run again after any history of publications. *Descriptor closure*
   demands the least extension, so it rejects an extra export as well as a
   missing one. Generalize a law in `proofs/law.rs` before adding a narrow one.
4. **Check the Rust that Cargo builds.** Include the production file through
   `checked!` in `proofs/verify.rs`. A copied model reaches only R1. Show that
   callers meet preconditions. Keep trusted contracts in `proofs/adapters.rs`
   and name them in the Boundary column. Search the pinned vstd before writing
   a lemma. Lemmas for a module-level `broadcast use` belong in `law.rs` or a
   child module.
5. **Reject the bug before fixing it.** Commit the failing law on its own, with
   the program from step 1 in the message. On a pull request, let the `verus`
   job report the rejection before pushing the repair, because a new push
   cancels the run. Add a failing test only where a proof is infeasible. A
   review ends with the failing law.
6. **Challenge a new or changed law.** Verify the unchanged sources. In a
   disposable checkout, apply a few fitting defects one at a time and keep
   `proofs/` unchanged. Use [rows](../../../proofs/README.md#mutations) of the
   affected guarantee, a new defect in the changed decision or candidates from
   `cargo mutants --workspace --list --in-diff changes.diff`. The diagnostic
   must point at the guarantee's contract. A timeout decides nothing. Add a
   row when the proofs had accepted the defect. A changed function body alone
   needs only the usual proof and test runs.
7. **Run real programs.** After a solver or lowering change, compile and run
   the largest programs among the upstream suites and benchmarks before
   polishing proofs. They have failed on trees whose proofs and tests all
   passed. A new failure returns to step 1.
8. **Finish.** Delete redundant proofs, and tests whose observable behavior a
   law now covers. Reverify. Update README levels and boundaries. Report line
   deltas for production, inline contracts, proofs and tests, compiler costs,
   component size, lost guarantees and added trust.

## Scaling goals

When the goal is compile time or memory, choose the bound before reading the
implementation and state it in quantities of the program being compiled.
Descriptor transfer may read ΔP entries, one per newly enabled delivery. Guard
cost clauses with `work()` or `space()` from `proofs/verify.rs`.

## Verus references

[Agent workflow](https://verus-lang.github.io/verus/guide/llmforverusproof.html) · [Debugging](https://verus-lang.github.io/verus/guide/checklist.html) · [Type invariants](https://verus-lang.github.io/verus/guide/container_bst_type_invariant.html) · [Broadcast lemmas](https://verus-lang.github.io/verus/guide/broadcast_proof.html) · [Performance](https://verus-lang.github.io/verus/guide/performance.html)

Fetch the pinned Verus source once. Both commands then support `nix --offline`.

```sh
version=$(nix eval --raw .#verus.version)
src=$(nix flake prefetch --json "https://github.com/verus-lang/verus/archive/refs/tags/release/$version.tar.gz" | jq -er .storePath)/source
```

Search `$src/vstd` for lemmas. Find guide chapters in `$src/docs/guide/src/SUMMARY.md`.
