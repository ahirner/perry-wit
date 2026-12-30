---
name: develop-verus-proofs
description: Facts about the Verus proofs of Perry-WIT, such as their harness,
  commands, topics and references. Use it together with a general method for
  Verus proofs when you develop, simplify or review proofs of this compiler.
---

# Develop Verus proofs

The [proof README](../../../proofs/README.md) lists the guarantees with their
levels and limits, what lies outside the proofs, the assumptions, and the
commands. Update it with each law.

## Harness

- [`proofs/verify.rs`](../../../proofs/verify.rs) includes the production source
  of each checked module next to its laws in `proofs/`. A new module needs a line
  there.
- Production carries contracts only as attributes under
  `cfg_attr(verus_keep_ghost, …)`. Lemmas reach it through the module-level
  `broadcast use` of its proof file.
- Trusted contracts belong in `proofs/adapters.rs`. Verus rejects one elsewhere.
- Proof code is the content of `proofs/` and these attributes.
- Guarantees reach level R3 only if a law connects the producer of a fact to its
  consumer. *Dense arrays* verified while the frontend dropped a constant loop
  limit and boxed the whole array, because its boundary trusted the frontend's
  bounds.

## Topics

| Topic | Production files |
| --- | --- |
| Numbers | `runtime/abi/src/layout/{range,numeric,native}.rs`, `crates/perry-mir/src/{facts/carriers,ranges/slack,attrs/keys}.rs` |
| Compile time | `crates/perry-frontend/src/engine/solve/{subscriptions,property,effects,events,locations}.rs`, `crates/perry-mir/src/facts/requirements.rs`, `runtime/abi/src/join.rs` |
| Variables | `crates/perry-frontend/src/engine/solve/variables.rs`, `crates/perry-frontend/src/hir_compat/iterations.rs` |
| Types | `crates/perry-frontend/src/engine/types/{fields,algebra,arguments,slots,storage,unions,joins,records}.rs`, `crates/perry-frontend/src/engine/types/idx/{form,dense}.rs` |

## Mutation

`proofs/accepted.txt` is the baseline of `scripts/mutate.py`.

- `--accepted FILE...` judges the listed mutants of these files and drops the
  newly rejected ones from the list.
- `FILE...` judges the others and fails if the proofs accept one.
- `proofs/defects.toml` holds past bugs that cargo-mutants cannot generate.

## References

- Node is the reference for observable behavior.
- After a solver or lowering change, run `scripts/check.sh upstream`. These
  programs have failed on trees whose proofs and tests all passed.
- Test262 is held out. CI runs it on each push and reports lost and gained cases.
  Take defects from the laws, the language specification and our own programs,
  not from its cases or its list of failures. Before a push, state for each
  commit how many cases it will gain. Look up a case only after it was lost.
- Let the Verus job report a failing law before pushing the repair. Push it while
  the pull request is a draft, because a draft skips Test262. A new push cancels
  the run.
- Report compile time and component size besides the general measures.
