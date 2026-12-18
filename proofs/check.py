"""Verify the Rust decisions used by the compiler and runtime in this checkout."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parents[1]

VERSION = "0.2026.12.13.c2ee748"
ARCHIVES = {
    ("Darwin", "arm64"): ("arm64-macos", "cd4dadc450ecead8bc9b52a7e14f8da43d9d38d4fc57f157a23fc06a08afa6e3"),
    ("Darwin", "x86_64"): ("x86-macos", "70042d176161d91590d1fc5ba785dcc510ae02ffeec040948108c99a96d2c4ef"),
    ("Linux", "aarch64"): ("arm64-linux", "5911851bd2a2083bf4072359f14d06c57f92c31ab17237f6e75506f3d4dfc5ac"),
    ("Linux", "x86_64"): ("x86-linux", "89abcab3d7c28414c3f6b8a438e67a5d1f45d4432e67a6f565130be60d76e865"),
}


def verifier(work):
    system = platform.system()
    target, digest = ARCHIVES[system, platform.machine()]
    url = f"https://github.com/verus-lang/verus/releases/download/release/{VERSION}/verus-{VERSION}-{target}.zip"
    archive = Path(subprocess.check_output(
        ["nix-prefetch-url", "--print-path", "--type", "sha256", url, digest], text=True
    ).splitlines()[-1])
    if hashlib.file_digest(archive.open("rb"), "sha256").hexdigest() != digest:
        raise ValueError(f"unrecognized verifier archive {archive}")
    with zipfile.ZipFile(archive) as package:
        package.extractall(work)
    dist = work / f"verus-{target}"
    driver = dist / "rust_verify"
    z3 = dist / "z3"
    for binary in (driver, z3):
        binary.chmod(0o755)
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    lib = "DYLD_LIBRARY_PATH" if system == "Darwin" else "LD_LIBRARY_PATH"
    env = dict(os.environ, VERUS_Z3_PATH=str(z3), **{lib: f"{sysroot}/lib"})
    rust = subprocess.check_output(["rustc", "--version"], text=True).split()[1]
    solver = subprocess.check_output([z3, "--version"], text=True).strip()
    if rust != "1.100.1" or not solver.startswith("Z3 version 4.16.0 "):
        raise ValueError(f"unexpected proof tools {rust}, {solver}")
    print(f"Verus {VERSION}, {solver}, rustc {rust}")
    return [driver, "--sysroot", sysroot, "--no-cheating", "--rlimit", "30", "--edition=2024",
            "--crate-type", "lib", "--output-json", "--triggers-mode", "silent"], env


# Paths in Verus's report, including each decision needed by a caller.
TARGETS = {
    "protocol::GeneratedCalls": "new register_body target iteration",
    "protocol": "registry_keys at",
    "protocol::Planner": "generated_site resolve_runtime plan_runtime_call plan_iteration",
    "protocol::Evaluate": "apply_generated implicit_next",
    "sites::Site": "new",
    "property": "accumulated",
    "property::CallProbe": "evidence observed",
    "property::Value": "dynamic scalar",
    "property::Property": "item overlaps import_property unresolved",
    "property::Selector": "overlaps import_key member_part erases_origin residual property",
    "property::Write": "overlaps",
    "property::Provenance": "members is_open",
    "lookup": "nullish is_object",
    "lookup::Read": "data",
    "lookup::Entry": "is_data is_error_stack",
    "lookup::Memory": "check_key_base stored_entry local lookup_holder part member_value accessor data_value own_data read property_read",
    "decimal": "array_index",
    "property::Members": "walk fork",
    "words::OriginNode": "len",
    "words::OriginWord": "one empty pop is_empty behind exclude",
    "walk": "singleton pivot intern add_to_leaf include window identify change_size",
    "walk::Walk": "next present load addition into_loads",
    "walk::Fork": "halves",
    "walk::Difference": "partition split small",
    "transfer::Scope": "uncached step completed",
    "transfer::Parts": "single has include reflects_field",
    "transfer": "update_history inspect collect_properties first_update source_update connect attach scan linked_sources finished_scan reunite forwarded factor factor_lookup incremental parts ratchet registration admission solve discharge complete identities learn measure peak",
    "subscriptions::Memo": "cached remember clear",
    "transfer::Problem": "supported",
    "transfer::Input": "exact membership",
    "transfer::Keys": "append_keys",
    "transfer::Descriptors": "new insert exported seed first scanned",
    "transfer::Row": "new admit broadcast contributions",
    "transfer::Inventories": "new find register read offer propagate publish_property",
    "property::Inventory": "includes index",
    "transfer::Catalog": "request_inventory inventory_sources",
    "transfer::Wave": "notified consecutive",
    "dense": "materialize",
    "dense::IdxVec": "get at at_mut next_id push slot_with",
    "records": "field_index paired_records join_records",
    "records_spec": "projection lift_fields",
    "records::Join": "join",
    "form": "initial_forms integer_literal",
    "form::Form": "scalar fits_int32 widened is_array is_array_cell function",
    "absence::Absence": "admits_null admits_undefined join without ordered",
    "slots": "link linked previous",
    "slots::Target": "fact",
    "slots::Projection": "computed",
    "slots::Column": "opened candidates contains exclusive eligible_slot checked",
    "slots::Interest": "join ordered",
    "slots::Object": "own_data_slot accepts_caller_properties note",
    "slots::Selection": "projections next_slot project presence field_layout advance",
    "slots::Visibility": "exposed",
    "slots::Cursor": "all next entry advance",
    "fields": "contents with_absences",
    "fields::Storage": "may_reference field_storage",
    "algebra": "merge immediate accepts covers",
    "unions": "flatten reduce add intern finish union",
    "unions::Family": "extend",
    "unions::Scalars": "grouped",
    "shape::RegexShape": "join ordered",
    "sorted": "locate search include append",
    "scheduling::Reader": "index rank",
    "events::Fact": "key unique",
    "events::Point": "reader",
    "events::DynamicSource": "index distinct",
    "execution::Delivery": "threshold include can_change join",
    "subscriptions::Dependency": "wake",
    "subscriptions::Subscriptions": "row delivery check_reader read_cache finish_evaluation read project subscribe mark record observed",
    "lattice": "scalar_precision",
    "numeric::Tag": "fixed integer_signed",
    "numeric::Integer": "kind new tag signed bits limits covering join ordered exact_common register",
    "numeric::Interval": "hull within include envelope",
    "carriers::ArgumentDomain": "integer",
    "carriers::Range": "include within fits fits_exact_number converted intersect join widen",
    "carriers::Fact": "cast_range integer join needs_numeric needs_lossless_64",
    "carriers::ResultDomain": "return_value",
    "value::Width": "join ordered",
    "value::Presence": "absent admits test intersect join ordered",
    "keys::Ty": "absence is_nullish_or_never",
    "value::Demand": "join requirement width register result",
    "join::Monotone": "advance is_subset_of",
    "core::option::Option": "join ordered",
    "scan": "rows",
    "scan::Scan": "new then borrow at probe extent read pair queued pop pop_last push issue exact",
    "scan::Position": "index",
    "laws": "join_laws strict extend pointwise",
    "coverage": "cardinality replace_at bijection accumulated concatenate prefix last_witness membership",
    "fixed_point": "quiescent",
    "fixed_point::Frontier": "step",
    "fixed_point::Schedule": "step",
    "value::Representation": "value",
    "value::ValueFacts": "parameter join comparison joined_domain",
    "value::ValueState": "facts demand update require",
    "sharing": "combine place placement_history",
    "ports": "declared",
    "ports::Argument": "project",
    "ports::Contract": "input output",
    "ports::Port": "argument change",
    "binding": "mismatches missing matching signature initial_reads activated peer_activated rewire",
    "binding::Signature": "distance adjust",
    "binding::Binding": "child observe resolve refresh",
    "binding::Family": "admit",
    "worklist::Worklist": "set new insert slots contains is_empty pack cancel drain pop wave_history",
    "requirements::Job": "index",
    "requirements::Queue": "request",
    "requirements": "deliver begins offer_requirement service result_bound",
}


def diagnostic_bodies(log):
    """Executable VIR in the production files, without locations. Never verifier input."""
    for entry in log.read_text().split("\n;; ")[1:]:
        location, _, function = entry.partition("\n(Function\n ")
        if not function.startswith("(Fun :path perry_laws::"):
            continue
        path, _, rest = function.partition(") :mode Exec ")
        if not rest or " " in path.removeprefix("(Fun :path "):
            continue
        _, _, body = rest.partition(" :d () :body ")
        if body.startswith("(>"):
            # Verus numbers reads across the crate. An edit shifts later, unrelated reads.
            stable = re.sub(r"(\(ReadKind\s+\w+\s*\)\s+:id\s+)\d+", r"\1", body)
            yield Path(location.split(":")[0]), path, stable


def verify(tool, root, *, rejection=None, mode=None, mutations=()):
    command, env = tool
    if mode:
        command = [*command, "--cfg", mode]
    with tempfile.TemporaryDirectory() as logs:
        options = ["--log", "vir-simple", "--log", "vir-option=compact+no_span+no_type", "--log-dir", logs]
        if not mutations:
            options = []
        run = subprocess.run([*command, *options, "proofs/verify.rs"], cwd=root, env=env,
                             text=True, capture_output=True, timeout=300)
        if not run.stdout or (not rejection and run.returncode):
            raise ValueError(f"verifier failed\n{run.stderr}\n{run.stdout[:400]}")
        report = json.loads(run.stdout)
        result = report["verification-results"]
        if (report["verus"]["version"] != VERSION or not result["is-verifying-entire-crate"]
                or result["encountered-vir-error"]):
            raise ValueError(f"incomplete verification {result}\n{run.stderr}")
        checked = {f"{owner}::{method}" for owner, names in TARGETS.items() for method in names.split()}
        missing = [key for key in checked
                   if (key if key.startswith("core::") else f"perry_laws::{key}") not in report["func-details"]]
        if missing:
            raise ValueError(f"skipped decisions {missing}")
        fragments = {}
        if mutations:
            for file, method, body in diagnostic_bodies(Path(logs) / "crate-simple.vir"):
                for defect in mutations:
                    if (method.endswith("::" + defect.target.rsplit("::", 1)[-1])
                            and (root / file).resolve() == (root / defect.source).resolve()):
                        fragments.setdefault(defect.target, {})[method] = body
            absent = {d.target for d in mutations} - fragments.keys()
            if absent:
                raise ValueError(f"missing production bodies {absent}")
    if rejection:
        target, obligation = rejection
        defect, = mutations
        if not (run.returncode and not result["success"] and result["errors"] == 1
                and str(defect.source) in run.stderr
                and obligation in run.stderr and any(f"error: {reason}" in run.stderr for reason in (
                    "postcondition not satisfied", "invariant not satisfied", "loop invariant not satisfied",
                    "precondition not satisfied", "assertion failed"))):
            raise ValueError(f"expected failure of {target} at {obligation}\n{run.stderr}")
    else:
        if not result["success"] or result["errors"] or result["verified"] < len(checked):
            raise ValueError(f"verification failed {result}\n{run.stderr}")
        if run.stderr:
            print(run.stderr, end="")
        print(f"Checked {', '.join(sorted(checked))} ({result['verified']} verified)")
    return fragments


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        verify(verifier(Path(tmp)), ROOT)
    print(f"Proof wall time {time.monotonic() - start:.2f} s")
