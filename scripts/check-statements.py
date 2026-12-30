#!/usr/bin/env python3
"""Injects known defects into copies of the sources. Each must violate a stated contract."""

import concurrent.futures
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOLVE = "crates/perry-frontend/src/engine/solve"
TYPES = "crates/perry-frontend/src/engine/types"
CARRIERS = "crates/perry-mir/src/facts/carriers.rs"
LAYOUT = "runtime/abi/src/layout"

DEFECTS = {
    "a function in a block replaces a parameter of its name": (
        "crates/perry-frontend/src/source/scopes.rs",
        "matches!(declaration.by, Declarer::Parameter) || ",
        "",
    ),
    "a callee's delayed write counts as immediate (b9d4779f7)": (
        f"{SOLVE}/effects.rs",
        "pending.push((self.caller, write, when.after(self.when)));",
        "pending.push((self.caller, write, when));",
    ),
    "callers miss a grown callee (0a3e496c5)": (
        f"{SOLVE}/effects.rs",
        "            added.grown.push(function);\n",
        "",
    ),
    "unknown code writes to fresh objects only": (
        f"{SOLVE}/effects.rs",
        "        place: Place::Dynamic,\n        key: Property::Any,",
        "        place: Place::Fresh,\n        key: Property::Any,",
    ),
    "a new edit wakes no reader of its key": (
        f"{SOLVE}/property.rs",
        "        subs.announce(jobs, target);\n",
        "",
    ),
    "an undeclared member answers no read (e9d5bf862)": (
        f"{SOLVE}/property.rs",
        "            | (Self::Member(_), Change::Undeclared) => true,",
        "            => true,",
    ),
    "an announcement unsubscribes the reader in evaluation": (
        f"{SOLVE}/subscriptions.rs",
        "            row.readers.push(reader);\n",
        "",
    ),
    "a slot of objects takes a dynamic value unboxed": (
        f"{TYPES}/slots.rs",
        "let checks = !types.is_vacant(slot) && !types.may_reference(slot);",
        "let checks = !types.is_vacant(slot);",
    ),
    "a truncated literal keeps only its register's range (2eefbaaeb)": (
        CARRIERS,
        "range.or_truncated(register))",
        "Range::of(Some(register)))",
    ),
    "two integers share a register that misses their range (21d689cca)": (
        CARRIERS,
        "Some(common) if held.fits(common) =>",
        "Some(common) =>",
    ),
    "a product beyond 2^53 wraps (90cf1c868)": (
        f"{LAYOUT}/range.rs",
        "        if !held.is_subset_of(Interval::CONSECUTIVE_DOUBLES)\n            || observed",
        "        if observed",
    ),
    "the longest dense length counts as an index": (
        f"{LAYOUT}/native.rs",
        "        upper: dense_lengths().upper - 1,\n",
        "        upper: dense_lengths().upper,\n",
    ),
    "a rounded result keeps exact bounds (c748ed436)": (
        f"{LAYOUT}/range.rs",
        "            Precision::Double => exact.rounded_to_double(),",
        "            Precision::Double => exact,",
    ),
}


def survives(defect):
    path, correct, defective = defect
    with tempfile.TemporaryDirectory() as copy:
        for source in (file for tree in ("proofs", "crates", "runtime", "src") for file in (ROOT / tree).rglob("*.rs")):
            target = pathlib.Path(copy, source.relative_to(ROOT))
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.read_bytes())
        target = pathlib.Path(copy, path)
        text = target.read_text()
        if text.count(correct) != 1:
            return f"{path} contains the replaced text {text.count(correct)} times"
        target.write_text(text.replace(correct, defective))
        command = "rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs"
        verified = subprocess.run(command.split(), cwd=copy, capture_output=True, text=True)
        return None if "postcondition not satisfied" in verified.stderr else verified.stderr[-2000:]


with concurrent.futures.ThreadPoolExecutor(max(1, os.cpu_count() // 2)) as pool:
    accepted = {name: report for name, report in zip(DEFECTS, pool.map(survives, DEFECTS.values())) if report}
for name, report in accepted.items():
    print(f"No contract rejects this defect: {name}\n{report}")
sys.exit(bool(accepted))
