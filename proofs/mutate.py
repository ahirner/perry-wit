"""Rebuild isolated production defects and require both a witness and the intended Verus failure."""
from dataclasses import dataclass
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

import check
from check import ROOT


@dataclass(frozen=True)
class Defect:
    source: Path
    target: str
    original: str
    replacement: str
    obligation: str
    fixture: str
    failure: str
    mode: str | None = None
    edits: tuple[tuple[str, str], ...] = ()


WAKE = "a_missing_member_wakes_the_reader_and_changes_the_current_lookup"
STEP = "implicit_step_writes_reach_only_the_aliased_property"
COPY = "copying_descriptors_keeps_methods_and_their_aliases_under_the_original_keys"
MATRIX = "descriptor_work_tracks_the_image_and_retains_no_delivery_history"
ALIAS = "a_late_inspection_slot_cannot_detach_an_earlier_alias"
FRONT = Path("crates/perry-frontend/src")
SOLVE = FRONT / "engine/solve"
RECORDS = "record_pairs_match_names_and_keep_unmatched_fields_separate_from_indexes"
TRANSFER = SOLVE / "origins/inventory/transfer.rs"
REREAD = Defect(TRANSFER, "contributions",
                "while let Some(key) = scan.entry(out.reads.probe(i)) {",
                """while let Some(key) = scan.entry(out.reads.probe(i)) {
                    for j in 0..i {
                        let _ = scan.entry(out.reads.probe(j));
                    }""", "costed() ==> out.reads.traversed(", MATRIX, "redundant key traversal", "semantics_only")
REPLAY = Defect(TRANSFER, "contributions", "out.items.push((target, key));", "self.broadcast(key,out);",
                "costed() ==> out.items@.len()", MATRIX, "repeated descriptor derivation", "semantics_only")
RAW = Defect(TRANSFER, "contributions", "let scan = self.keys.exported();", "let scan=&self.keys.local;",
             "costed() ==> final(out).measured(", MATRIX, "repeated descriptor derivation", "semantics_only",
             (("out.items.push((target, key));", "out.items.push((target,forwarded(key)));"),))
HISTORY = Defect(TRANSFER, "admit", "let growth = match input {",
                 "if let Input::Descriptor(key)=input {self.history.push(key);}\n        let growth = match input {",
                 "space() ==> final(self).view().compact()", MATRIX, "retained deliveries", "ignore_space",
                 (("row! {", "row! {\n    history:Vec<Key>,"),
                  ("kind: address.1,\n            keys,\n            consumers,", "kind: address.1,\n            keys,\n            consumers,history:Vec::new(),")))
LOOKUP = Path("runtime/std/src/json/properties/read.rs")
DEFECTS = [
    Defect(Path("runtime/abi/src/join.rs"), "core::option::Option::join",
           "(Some(a), Some(b)) => Some(a.join(b)),", "(Some(a), Some(_)) => Some(a),",
           "least(self,other,out)", "type_table_canonical_unions_and_joins", "lost an absent alternative"),
    Defect(LOOKUP, "lookup_holder", """        if !self.checked(value, name) {
            return None;
        }
""", "", "guarded(old(self)", "lookup.js", "-19"),
    Defect(LOOKUP, "lookup_holder", "self.local(holder, name)", "self.local(value, name)",
           "heap().nearest(value,name,inherited)", "lookup.js", "-5"),
    Defect(LOOKUP, "check_key_base", "if is_object(self.tag(key)) {", "if !is_object(self.tag(key)) {",
           "before_key(old(self)", "lookup.js", "-14"),
    Defect(LOOKUP, "lookup::Memory::read", "matches!(mode, Read::Resolve)", "matches!(mode, Read::Data)",
           "heap().resolves(value,name,mode,out,", "lookup.js", "-5"),
    Defect(LOOKUP, "own_data", "self.data_value(entry).unwrap_or(null_mut())", "self.member_value(entry.slot)",
           "heap().fast(value,key,out)", "tools.js", "-2"),
    Defect(LOOKUP, "stored_entry", "self.tag(entry.slot) == ABSENT", "self.tag(entry.slot) == UNDEFINED",
           "heap().stored(storage,name)", "lookup.js", "-21"),
    Defect(SOLVE / "property.rs", "Selector::overlaps", "(Has(a), Member(_, b)) => a.overlaps(b, types),",
           "(Has(a), Member(_, b)) => a.overlaps(b, types) && !(matches!(a, Property::AnySymbol | Property::Symbol(_)) && b == Property::Any),",
           "out==matches_slot(types,self,other)", STEP, "next write missing from later read"),
    Defect(SOLVE / "subscriptions.rs", "record", "if self.row(fact).delivery.include(execution)",
           "if self.row(fact).delivery.include(execution) && !matches!(fact,Fact::Prototypes(_))",
           "recorded(*old(self),*final(self)", ALIAS, "first prototype did not wake reader"),
    Defect(SOLVE / "protocol.rs", "implicit_next", "self.reenter(owner, source);", "",
           "planned_iteration(", "reentry.ts", "Uncaught TypeError"),
    Defect(SOLVE / "protocol.rs","implicit_next","""        self.apply_generated(
            owner,
            index,
            Runtime::StepIterator,
            targets.step,
            &[state, Value::scalar(Ty::NUMBER)],
        );""", "", "planned_iteration(",STEP, "next write missing from later read"),
    Defect(SOLVE / "property.rs", "Selector::overlaps", "(Enumerated(..), Member(..)) => true,", "",
           "out==matches_slot(types,self,other)", COPY, "lost copied method"),
    Defect(SOLVE / "events.rs", "Point::reader", "Self::Invocation(call) => Reader::Callback(call),",
           "Self::Invocation(_) => Reader::Body(owner),", "out == crate::subscriptions::current(",
           "merging_equal_layouts_resubscribes_readers_of_the_retired_location", "left: [Body("),
    Defect(SOLVE / "property.rs", "exclusive_data", "Selector::Member(_, k) | Selector::Absent(k) => {", "Selector::Member(_,k) => {",
           "examined(types,field,old(self)", "a_computed_write_changes_the_layout_of_an_existing_name","stale slot after deletion"),
    REREAD, REPLAY, RAW, HISTORY,
    Defect(TRANSFER, "admit", "!matches!(growth, Growth::Duplicate)",
           "matches!(growth,Growth::Forward(_))", "queued(old(self).view()", ALIAS, "coalescing hid local key"),
    Defect(FRONT / "engine/types/fields.rs","field_storage",
           "if self.covers(layout, stored)", "if stored==Ty::DYNAMIC || self.covers(layout,stored)",
           "joined(old(self),final(self),initial,stored,out)", "storage.js",
           "Uncaught TypeError: JSON value does not match the declared schema"),
    Defect(SOLVE / "subscriptions.rs", "mark", "let mut active = None;",
           "if matches!(fact, Fact::Writes(_)) { self.cache.clear(); } let mut active = None;",
           "costed() && (fact is Writes", COPY,
           "projection visits at 4, 8 and 16", "semantics_only"),
    Defect(SOLVE / "subscriptions.rs","wake","pending.insert(reader);",
           "if self.projected != Some(evaluation) { pending.insert(reader); }",
           "offers(*old(pending),*pending,",WAKE,"alias did not wake reader"),
    Defect(SOLVE / "subscriptions.rs","wake","                cache.clear();","",
           "coherent(*old(cache)",WAKE,"stale lookup"),
    Defect(SOLVE / "subscriptions.rs","mark","let mut active = None;",
           "self.evaluation=self.evaluation.wrapping_add(1); let mut active = None;",
           "retained(*old(self)",ALIAS,"stale aggregate after registering the second origin"),
    Defect(SOLVE / "subscriptions.rs","mark","active = Some(self.reader(owner));",
           "active = None;","marked(*old(self)",WAKE,"stale lookup"),
    Defect(SOLVE / "subscriptions.rs", "subscribe", "if project {",
           "if project && !matches!(fact, Fact::Storage(_)) {", "added(*old(self)",
           WAKE, "stale payload in an existing slot"),
    Defect(FRONT / "engine/types/records.rs", "join_records",
           "types.join(left, right)", "types.join(left, left)", "assert(covers_both(types,left,right",
           RECORDS, "lost present field"),
]


def run(root, *args, check_status=True):
    env = os.environ.copy()
    if args[0] == "cargo" and root != ROOT:
        # Cargo can reuse a newer artifact for the same package in a sibling checkout.
        env["CARGO_TARGET_DIR"] = str(root / "target")
        env["PERRY_RUNTIME_TARGET_DIR"] = str(root / "target/embedded-runtime")
    process = subprocess.run(args, cwd=root, text=True, capture_output=True, timeout=1800, env=env)
    if process.returncode and check_status:
        raise RuntimeError(f"{args} failed\n{process.stderr}\n{process.stdout}")
    return process


def package(fixture):
    if fixture.endswith((".ts", ".js")):
        return "perry-wit"
    return "perry-frontend"


def build(root, fixture):
    flags = ["--locked", "--message-format=json-render-diagnostics"]
    if fixture.endswith((".ts", ".js")):
        args = ["build", "--bin", "perry-wit", "--release",
                "--config", "profile.release.opt-level=3", "--config", "profile.release.lto=false",
                "--config", "profile.release.strip=false", "--config", 'profile.release.panic="unwind"']
    else:
        crate = package(fixture)
        args = ["test", "--no-run", "--lib", "-p", crate,
                "--config", f"profile.test.package.{crate}.debug=0"]
    output = run(root, "cargo", *args, *flags)
    executables = [item["executable"] for item in map(json.loads, output.stdout.splitlines())
                   if item.get("executable")]
    executable, = executables
    return Path(executable)


def witness(root, work, binary, fixture, failure=None):
    if not fixture.endswith((".ts", ".js")):
        result = run(root, binary, fixture, check_status=False)
        if "running 1 test" not in result.stdout:
            raise ValueError("solver witness skipped")
        if failure is None and not result.returncode:
            return
        if failure and result.returncode and failure in result.stdout + result.stderr:
            return
        raise ValueError(result.stdout + result.stderr)

    source = (ROOT / "tests/fixtures/observations" / fixture).read_text()
    script = work / fixture
    script.write_text(source + "\nconsole.log(run(1),run(0))\n")
    reference = run(work, "node", "--no-warnings", "--frozen-intrinsics", script).stdout
    wasm = work / "test.wasm"
    compiler = run(root, binary, script, "--wit", work / "wit", "--world", "test",
                   "-o", wasm, check_status=False)
    if compiler.returncode:
        raise ValueError(compiler.stderr)
    guest = run(work, "wasmtime", "-W", "component-model-async=y", wasm, check_status=False)
    if not failure and guest.returncode == 0 and guest.stdout == reference:
        return
    if failure and guest.stdout != reference:
        if failure.startswith("-") and guest.returncode == 0 and guest.stdout.split() == [failure, failure]:
            return
        if failure.startswith("Uncaught ") and failure in guest.stderr + guest.stdout:
            return
    raise ValueError(f"expected {reference!r}, got {guest.stdout!r} {guest.stderr!r}")


def matrix(root, binary, defect=None):
    result = run(root, binary, MATRIX, "--nocapture", check_status=False)
    rows = re.findall(r"height=(\d+) width=(\d+) late=(true|false) image=(\d+) repeats=(\d+) attempts=(\d+) records=(\d+) probes=(\d+)", result.stdout)
    expected = []
    for width in (8, 16, 32, 64, 128, 256):
        for height, late, image in ((1, True, 1), (width, False, 1), (width, True, 1), (width, False, width), (width, True, width)):
            repeats = height * width
            attempts = image * width
            records = height + (1 + image) * width + (image == 1)
            if defect is RAW and late:
                attempts = height * width
            if defect is REPLAY and late:
                attempts = image * width * (width + 1) // 2
            if defect is HISTORY:
                records += height + attempts + repeats
            visible = height if defect is RAW else image
            probes = width * (1 + visible) if late else width
            if defect is REREAD and late:
                probes += width * (image * (image - 1) // 2)
            expected.append(tuple(map(str, (height, width, str(late).lower(), image, repeats, attempts, records, probes))))
    if (rows != expected or "running 1 test" not in result.stdout
            or bool(result.returncode) != (defect not in (None, REREAD))
            or (result.returncode and defect.failure not in result.stdout + result.stderr)):
        raise ValueError(f"unexpected witness {result.stdout} {result.stderr}")
    print(f"{defect.failure if defect else 'control'} keys, consumers, late, image, repeats, attempts, records, probes {rows[-5:]}", flush=True)


def mutate(original, defect):
    changed = original
    for before, after in ((defect.original, defect.replacement), *defect.edits):
        if changed.count(before) != 1:
            raise ValueError(f"expected one mutation point in {defect.target} at {before}")
        changed = changed.replace(before, after)
    if changed == original:
        raise ValueError(f"mutation missed {defect.target}")
    return changed


def exercise(work, checkout, verifier, defects):
    (work / "wit").mkdir(exist_ok=True)
    (work / "wit/world.wit").write_text("package test:law; world test { include wasi:cli/command@0.3.0; }")
    control = check.verify(verifier, ROOT, mutations=defects)
    executables = {}
    for fixture in dict.fromkeys(d.fixture for d in defects):
        target = package(fixture)
        if target not in executables:
            executables[target] = build(ROOT, fixture)
        binary = executables[target]
        if fixture == MATRIX:
            matrix(ROOT, binary)
        else:
            witness(ROOT, work, binary, fixture)
        print(f"control passed {fixture}", flush=True)

    files = run(ROOT, "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard")
    for file in filter(None, files.stdout.split("\0")):
        path = checkout / file
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / file, path)
    for defect in defects:
        path = checkout / defect.source
        original = path.read_text()
        path.write_text(mutate(original, defect))
        print(f"building mutant {defect.target} ({defect.obligation})", flush=True)
        binary = build(checkout, defect.fixture)
        if defect.fixture == MATRIX:
            matrix(checkout, binary, defect)
        else:
            witness(checkout, work, binary, defect.fixture, defect.failure)
        if defect.mode:
            check.verify(verifier, checkout, mode=defect.mode)
        mutated = check.verify(verifier, checkout, rejection=(defect.target, defect.obligation),
                               mutations=[defect])
        before, after = control[defect.target], mutated[defect.target]
        if before.keys() != after.keys() or sum(before[key] != after[key] for key in before) != 1:
            raise ValueError(f"expected exactly one changed executable for {defect.target}")
        print(f"caught {defect.target} on {defect.fixture} ({defect.obligation})", flush=True)
        path.write_text(original)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        exercise(work, work / "checkout", check.verifier(), DEFECTS)
