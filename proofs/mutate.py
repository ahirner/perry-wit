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
LINK = "accessor_connections_follow_growth_on_the_same_call_edge"
CYCLE = "descriptor_derivations_survive_late_consumers_cycles_and_evictions"
COPY = "copying_descriptors_keeps_methods_and_their_aliases_under_the_original_keys"
MATRIX = "descriptor_work_tracks_the_image_and_retains_no_delivery_history"
ALIAS = "a_late_inspection_slot_cannot_detach_an_earlier_alias"
DEMAND = "call_selection_and_return_demand_ratchet"
NEAREST = "share_contexts_with_the_narrowest_compatible_parameter"
FRONT = Path("crates/perry-frontend/src")
MIR = Path("crates/perry-mir/src/facts")
SOLVE = FRONT / "engine/solve"
ARRAY = "array_lengths_follow_aliases_calls_and_growth"
OBSERVED = "return_ranges_include_each_converted_branch"
LOSSLESS = "mixed_integer_storage_preserves_wide_values"
RECORDS = "record_pairs_match_names_and_keep_unmatched_fields_separate_from_indexes"
REREAD_INPUT = Defect(MIR / "binding.rs", "signature",
                      "let (kind, state) = call.argument(positions.at(i));",
                      """for j in 0..i {
            let _ = call.argument(positions.at(j));
        }
        let (kind, state) = call.argument(positions.at(i));""",
                      "costed() ==> positions.probes()==old(positions).probes()+args@.len()",
                      DEMAND, "repeated argument read", "semantics_only")
RESELECT = Defect(MIR / "binding.rs", "resolve",
                  """        if matches!(self.status, Status::Current(_)) {
            return None;
        }
""", "", "costed() ==> selection_reads(", DEMAND, "reselected without new evidence", "semantics_only")
TRANSFER = SOLVE / "origins/inventory/transfer.rs"
REREAD = Defect(TRANSFER, "contributions",
                "while let Some(key) = scan.entry(out.reads.at(i)) {",
                """while let Some(key) = scan.entry(out.reads.at(i)) {
                    for j in 0..i {
                        let _ = scan.entry(out.reads.at(j));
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
SLOTS = SOLVE / "origins/slots.rs"
FIELDS = "named_field_layout_only_visits_applicable_slots"
RESCAN = Defect(SLOTS, "candidates",
                "Member(p, n @ Property::Field(_)) | Own(p, n @ Property::Field(_)) => {\n                (Member(p, n), head.computed(id), true)\n            }", "",
                "self.indexed_scan(query,out)", FIELDS, "replayed unrelated named slots",
                "semantics_only")
MIXED_RESCAN = Defect(SLOTS, "candidates", "Member(p, n @ Property::Field(_)) | Own(p, n @ Property::Field(_)) => {",
                      """Member(p, n @ Property::Field(_)) if head.computed(id).is_none() => (Member(p, n), None, true),
            Own(p, n @ Property::Field(_)) => {""",
                      RESCAN.obligation, FIELDS, RESCAN.failure, "semantics_only")
SYMBOL_RESCAN = Defect(SLOTS, "candidates",
                       """let sparse = matches!(
                    query,
                    Member(_, Property::AnySymbol | Property::Symbol(_))
                        | Own(_, Property::AnySymbol | Property::Symbol(_))
                        | Selector::Has(Property::AnySymbol | Property::Symbol(_))
                );""", "let sparse = false;", RESCAN.obligation, FIELDS, RESCAN.failure, "semantics_only")
REVISIT_MISS = Defect(SLOTS, "exclusive", "cursor.exact.is_none() && matches!(field, Property::Field(_))\n                    || ", "",
                      "self.checked_guards(field,guards.log())", FIELDS, RESCAN.failure, "semantics_only")
REREAD_SLOT = Defect(SLOTS, "field_layout", "let Some(pair) = self.project",
                     "let first = state.value; let Some(pair) = self.project",
                     "self.column.scanned(self.key,state.value,", FIELDS, RESCAN.failure, "semantics_only",
                     (("let ty = pair.1.ty;", "let _ = first.next(self.column.table, &mut state.visits); let ty = pair.1.ty;"),))
REREAD_PROJECT = Defect(SLOTS, "next_slot", "let before = state.value;",
                        "let before = state.value;\n            let _ = before.next(self.column.table, &mut state.visits);",
                        "self.column.scanned(self.key,", FIELDS, RESCAN.failure, "semantics_only")
GROWTH = "growing_source_sets_deliver_only_changed_members"
PREFIX = Defect(SOLVE / "origins/walk.rs", "partition", "return Step::Split(left, right)",
                "return Step::Scan", "self.planned(sets.universe(),", GROWTH,
                "replayed earlier sources", "semantics_only")
EXHAUSTED = Defect(SOLVE / "origins/walk.rs", "addition",
                   "while prior.rest.is_some() && prior.active.behind(self.active) {",
                   "while prior.active.behind(self.active) {",
                   "costed() ==> old(prior).prior_reads(", GROWTH, "rechecked exhausted prior", "semantics_only")
REREAD_WORD = Defect(SOLVE / "origins/walk.rs", "singleton", "*checks.read(sets.pool(), start) == word",
                     "{ let _ = checks.read(sets.pool(), start); *checks.read(sets.pool(), start) == word }",
                     "costed() ==> final(checks).probes()", GROWTH, "reread a singleton word", "semantics_only")
LOOKUP = Path("runtime/std/src/json/properties/read.rs")
DEFECTS = [
    Defect(Path("runtime/abi/src/join.rs"), "core::option::Option::join",
           "(Some(a), Some(b)) => Some(a.join(b)),", "(Some(a), Some(_)) => Some(a),",
           "least((),self,other,out)", "type_table_canonical_unions_and_joins", "lost an absent alternative"),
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
    Defect(SLOTS, "Object::note", "if state.advance(offer) {", "if state.advance(offer) && offer != Interest::Ready {",
           "changed_interest(", "shared_callbacks_do_not_expand_the_call_tree", "fixed-point check discovered a dependency"),
    Defect(SLOTS, "candidates", "if a.index() > b.index() => (exact, deletion)", "if a.index()<b.index()=>(exact,deletion)",
           "self.indexed(id,query,key,exact,deletion,cursor)", "matching_deletions_keep_their_place_among_computed_writes",
           "reordered deletion"),
    PREFIX, EXHAUSTED, REREAD_WORD,
    RESCAN, MIXED_RESCAN, SYMBOL_RESCAN, REVISIT_MISS, REREAD_SLOT, REREAD_PROJECT,
    Defect(SOLVE / "property.rs", "Selector::overlaps", "(Enumerated(..), Member(..)) => true,", "",
           "out==matches_slot(types,self,other)", COPY, "lost copied method"),
    Defect(SLOTS, "accepts_caller_properties", " || delivery != Delivery::Never", "",
           "out==(!(self.name is Alloc)", "copies_keep_getter_results_separate_by_key", "failed: saved"),
    Defect(SOLVE / "events.rs", "Point::reader", "Self::Invocation(call) => Reader::Callback(call),",
           "Self::Invocation(_) => Reader::Body(owner),", "out == crate::subscriptions::current(",
           "merging_equal_layouts_resubscribes_readers_of_the_retired_location", "left: [Body("),
    Defect(SLOTS, "projections", "readers.subscribe(self.reader, self.column.target.fact(), PROJECT)",
           "readers.subscribe(self.reader, self.column.target.fact(), false)",
           "self.column.target.source(),self.reader,PROJECT)", LINK, "delivery did not invalidate the receiver set"),
    Defect(SLOTS,"project","readers.subscribe(self.reader, Fact::Storage(row.slot), PROJECT);",
           "readers.subscribe(self.reader,Fact::Storage(row.slot),false);","assert(self.yields(",WAKE,"stale payload in an existing slot"),
    Defect(SLOTS, "exclusive", "Selector::Member(_, k) | Selector::Absent(k) => {", "Selector::Member(_,k) => {",
           "self.checked(", "a_computed_write_changes_the_layout_of_an_existing_name","stale slot after deletion"),
    Defect(SLOTS,"next_slot","if !key.overlaps(field, types) {",
           "if field==Selector::Member(Part::Data,Property::Any) || !key.overlaps(field,types){",
           "!self.selects(types,i)","a_computed_write_changes_the_layout_of_an_existing_name","lost overlapping write"),
    Defect(MIR / "carriers.rs", "carriers::Fact::join", "if fact.needs_lossless_64()",
           "if fact == Self::Integer(Integer::U64)", "self.combined(other,left,right,out)",
           LOSSLESS, "lost signed integer precision"),
    Defect(MIR / "carriers.rs", "carriers::Range::widen", "span.envelope()",
           "Interval { lower: i128::MIN, upper: i128::MAX }",
           "hull.inside(i) && floor.inside(i) ==> out.inside(i)", ARRAY, "widening lost a common carrier"),
    Defect(MIR / "carriers.rs", "carriers::Range::join", "a.hull(b)",
           "a.hull(a)", "least((),self,other,out)", OBSERVED, "lost converted branch"),
    REREAD, REPLAY, RAW, HISTORY,
    Defect(TRANSFER,"offer","if fresh && matches!(input, Input::Descriptor(_))",
           "if matches!(growth,Growth::Forward(_)) && matches!(input,Input::Descriptor(_))",
           ".notified(wave(",ALIAS,"coalescing hid local key"),
    Defect(TRANSFER, "Parts::reflects_field", "_ => self.has(Part::Getter) || self.has(Part::Setter),", "_ => self.has(part),",
           "out==self.reflects(part)", "copies_keep_getter_results_separate_by_key", "getter descriptor omitted its setter field"),
    Defect(TRANSFER,"includes","self == Self::Own || part != Part::Data","self == Self::Accessors || part != Part::Data",
           "out==(part!=Part::Data",CYCLE,"late property missing from early inspection"),
    Defect(TRANSFER,"publish_property","if kind.includes(key.0) {",
           "if kind.includes(key.0) && kind == Inventory::Accessors {",
           ".published_next(",CYCLE,"late property missing from early inspection"),
    Defect(TRANSFER,"read","readers.project(reader, Fact::Inventory(id));","readers.read(reader,Fact::Inventory(id));",
           "crate::subscriptions::added(",CYCLE,"late property missing from early inspection"),
    Defect(TRANSFER.parent / "cache.rs","cached","row.inventory[query.1.index()]",
           "row.inventory[Inventory::Own.index()]", "out==self.entry(query)",LINK,"missed accessor at first inspection"),
    Defect(TRANSFER,"append_keys","self.offer(offers.probe(key));","if key.0!=Part::Getter {self.offer(offers.probe(key));}",
           "self.entries()==ordered_union(",LINK,"missed accessor at first inspection"),
    Defect(TRANSFER,"seed","if kind.includes(part) =>",
           "if kind.includes(part) && part==Part::Data=>",
           "prior.scanned(",LINK,"missed accessor at first inspection"),
    Defect(TRANSFER,"request_inventory","readers.mark(pending, Fact::Origin(source));","",
           "issue(old(self)",LINK,"caller missed demand"),
    Defect(FRONT / "engine/types/fields.rs","field_storage",
           "if super::algebra::covers(self, layout, stored)", "if stored==Ty::DYNAMIC || super::algebra::covers(self,layout,stored)",
           "covers_both(final(self),initial,stored,out)", "storage.js",
           "Uncaught TypeError: JSON value does not match the declared schema"),
    RESELECT, REREAD_INPUT,
    Defect(MIR.parent / "worklist.rs","cancel","self.canceled > entries / 2","self.canceled == entries",
           "space() ==> final(self).stale()", "pending_order_for_reactivated_readers",
           "queue retained canceled visits","ignore_space"),
    Defect(SOLVE / "subscriptions.rs", "mark", "let mut active = None;",
           "if matches!(fact, Fact::Writes(_)) { self.cache.clear(); } let mut active = None;",
           "costed() && (fact is Writes", COPY,
           "projection visits at 4, 8 and 16", "semantics_only"),
    Defect(SOLVE / "subscriptions.rs","wake","pending.insert(reader);",
           "if self.projected != Some(evaluation) { pending.insert(reader); }",
           "old(pending).offers(*pending,",WAKE,"alias did not wake reader"),
    Defect(SOLVE / "subscriptions.rs","wake","                cache.clear();","",
           "coherent(*old(cache)",WAKE,"stale lookup"),
    Defect(SOLVE / "subscriptions.rs","mark","let mut active = None;",
           "self.evaluation=self.evaluation.wrapping_add(1); let mut active = None;",
           "retained(*old(self)",ALIAS,"stale aggregate after registering the second origin"),
    Defect(SOLVE / "subscriptions.rs","mark","active = Some(self.reader(owner));",
           "active = None;","marked(*old(self)",WAKE,"stale lookup"),
    Defect(FRONT / "engine/types/algebra.rs", "immediate",
           "(Ty::BOTTOM, t) | (t, Ty::BOTTOM) => Some(t),",
           "(Ty::BOTTOM, Ty::NEVER) | (Ty::NEVER, Ty::BOTTOM) => Some(Ty::BOTTOM),\n"
           "        (Ty::BOTTOM, t) | (t, Ty::BOTTOM) => Some(t),", "atomic(types,",
           "nested_array_joins_reach_a_fixed_point_in_one_pass", "empty cell stayed pending"),
    Defect(FRONT / "engine/types/algebra.rs", "immediate",
           "left.fits_int32() && right", "left.fits_int32() || right", "atomic(types,",
           "scalar_bounds_preserve_bits_and_context", "assertion"),
    Defect(FRONT / "engine/types/idx/form.rs", "widened",
           "Self::BooleanLiteral(_) => Ty::BOOLEAN,", "Self::BooleanLiteral(_) => ty,", "self.widened_to(ty,out)",
           "scalar_bounds_preserve_bits_and_context", "unwidened boolean literal"),
    Defect(FRONT / "engine/types/algebra.rs", "immediate",
           "Some(left.widened(a))", "Some(a)", "atomic(types,",
           "scalar_bounds_preserve_bits_and_context", "lost the false alternative"),
    Defect(FRONT / "engine/types/records.rs", "join_records",
           "algebra::merge(types, left, right, Mode::Plain)", "algebra::merge(types, left, left, Mode::Plain)", "covers_both(",
           RECORDS, "lost present field"),
    Defect(MIR / "value.rs", "return_value",
           "value.range = value.domain.cast_range(value.range, width);", "", "self.returned(",
           OBSERVED, "lost converted branch"),
    Defect(MIR / "rewrite/sharing.rs", "place", "fit.width < old.width", "fit.width > old.width",
           "extend_best(", NEAREST, "expected the nearest lossless parameter"),
]


def run(root, *args, check_status=True):
    env = os.environ.copy()
    if DEMAND in args:
        env["PERRY_PRINT_SPECIALIZATIONS"] = "1"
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
    return "perry-mir" if fixture in (DEMAND, NEAREST, OBSERVED, ARRAY, LOSSLESS) else "perry-frontend"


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


def growth(root, binary, control=None, defect=None):
    result = run(root, binary, GROWTH, "--nocapture", check_status=False)
    rows = [tuple(map(int, row)) for row in re.findall(
        r"^source width (\d+) visits (\d+) current (\d+) prior (\d+) regions (\d+) attempts (\d+) batch (\d+) misses (\d+) comparisons (\d+)$",
        result.stdout, re.MULTILINE)]
    if ("running 1 test" not in result.stdout or [n for n, *_ in rows] != [2 ** i for i in range(3, 13)]
            or any(calls != n or attempts != n for n, calls, _, _, _, attempts, *_ in rows)):
        raise ValueError(f"source observations diverged {result.stdout} {result.stderr}")
    if defect is None:
        if result.returncode or any(row[-2] or row[-1] != row[0] for row in rows):
            raise ValueError(f"unmodified connection work failed {rows}")
    elif not result.returncode or defect.failure not in result.stdout + result.stderr:
        raise ValueError(f"missing work failure {rows}")
    elif defect is REREAD_WORD:
        if any(row[:-1] != prev[:-1] or row[-1] != 2 * prev[-1] for prev, row in zip(control, rows)):
            raise ValueError(f"expected only duplicate comparison reads {rows}")
    elif defect is EXHAUSTED:
        if any(row[-2] != row[0] or row[-3] != prev[-3] for prev, row in zip(control, rows)):
            raise ValueError(f"missing repeated misses {rows}")
    elif any(row[2] <= prev[2] or row[2] < row[0] * (row[0] - 1) // (2 * 32)
             for prev, row in zip(control[-3:], rows[-3:])):
        raise ValueError(f"missing prefix replay {rows}")
    print(f"sources, requests, current and prior reads, regions, deliveries, batch reads, misses and comparisons {rows}", flush=True)
    return rows


def fields(root, binary, control=None, defect=None):
    result = run(root, binary, FIELDS, "--nocapture", check_status=False)
    rows = [tuple(map(int, row)) for row in re.findall(
        r"^fields (\d+) (\d+) (\d+) (\d+) (\d+)$", result.stdout, re.MULTILINE)]
    expected = [(n, d) for n in (8, 16, 32, 64, 128, 256) for d in (0, 1)]
    if ([(n, d) for n, d, *_ in rows] != expected or "running 1 test" not in result.stdout
            or bool(result.returncode) != bool(defect)
            or (defect and defect.failure not in result.stdout + result.stderr)):
        raise ValueError(f"unexpected field answers or work {result.stdout} {result.stderr}")
    for (_, _, a, b, c), (n, computed, x, y, z) in zip(control or [], rows):
        if defect in (RESCAN, SYMBOL_RESCAN) or (defect is MIXED_RESCAN and computed):
            if x < n*n or min(x-a, y-b, z-c) <= 0:
                raise ValueError(f"missing unrelated field scans {rows}")
        else:
            visited = n + 3*n*computed
            projected = visited if defect is REREAD_PROJECT else 0
            layout = n if defect is REREAD_SLOT else projected
            own = (4 + 1) * n * computed if defect is REVISIT_MISS else 0
            if (x-a, y-b, z-c) != (layout, own, projected):
                raise ValueError(f"unexpected slot revisits {rows}")
    print(f"width, computed, layout probes, own-data probes, iterator probes {rows}", flush=True)
    return rows


def decisions(root, binary, control=None, defect=None):
    result = run(root, binary, DEMAND, "--nocapture", check_status=False)
    rows = [tuple(map(int, row.split())) for row in re.findall(r"^calls fan (.*)$", result.stdout, re.MULTILINE)]
    bodies = re.findall(r"^implementation (.*)$", result.stdout, re.MULTILINE)
    sizes = [8, 16, 32, 64, 128, 256]
    if [row[0] for row in rows] != sizes or len(bodies) != 4 * len(sizes):
        raise ValueError(f"incomplete selection witness {rows}")
    if control is None:
        if result.returncode or any(choices != n or returns != n
                                    for n, choices, _, _, returns, _, _ in rows):
            raise ValueError(f"unmodified selection witness failed {rows}")
    elif defect is REREAD_INPUT:
        previous, originals = control
        if result.returncode or bodies != originals or rows != [
                (n, decisions, slots + n, *rest) for n, decisions, slots, *rest in previous]:
            raise ValueError(f"expected identical functions and one extra read per call {rows}")
    else:
        previous, originals = control
        if not result.returncode or RESELECT.failure not in result.stdout + result.stderr:
            raise ValueError("stable evidence did not expose repeated selection")
        if bodies != originals or any(new[3:] != old[3:] or new[1] <= old[1] or new[2] < old[2]
                                      for old, new in zip(previous, rows)):
            raise ValueError("expected identical rewritten functions and excess selection work")
    print(f"sites, decisions, key slots, arguments, returns, generic, specialized {rows}", flush=True)
    return rows, bodies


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
        if fixture == GROWTH:
            sources = growth(ROOT, binary)
        elif fixture==FIELDS:
            lookups=fields(ROOT,binary)
        elif fixture==DEMAND:
            calls=decisions(ROOT,binary)
        elif fixture==MATRIX:
            matrix(ROOT,binary)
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
        if defect.fixture == GROWTH:
            growth(checkout, binary, sources, defect)
        elif defect.fixture == FIELDS:
            fields(checkout,binary,lookups,defect)
        elif defect.fixture == DEMAND:
            decisions(checkout, binary, calls, defect)
        elif defect.fixture==MATRIX:
            matrix(checkout,binary,defect)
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
        exercise(work, work / "checkout", check.verifier(work), DEFECTS)
