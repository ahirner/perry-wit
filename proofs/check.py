"""Verify the Rust decisions used by the compiler and runtime in this checkout."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def verifier():
    package = subprocess.check_output(
        ["nix", "build", "--no-link", "--print-out-paths", ".#verus"], cwd=ROOT, text=True
    ).strip()
    release = json.loads((Path(package) / "libexec/version.json").read_text())["verus"]
    driver = Path(package) / "bin/rust_verify"
    print(f"Verus {release['version']} with {release['toolchain']}")
    return [driver, "--no-cheating", "--rlimit", "30", "--edition=2024", "--crate-type", "lib",
            "--output-json", "--triggers-mode", "silent"], release["version"]


# Paths in Verus's report, including each decision needed by a caller.
TARGETS = {
    "protocol": "registry_keys at",
    "protocol::Planner": "generated_site plan_iteration",
    "protocol::Evaluate": "apply_generated implicit_next",
    "sites::Site": "new",
    "property::CallProbe": "evidence observed",
    "property::Value": "dynamic scalar",
    "property::Property": "overlaps import_property unresolved",
    "property::Selector": "overlaps import_key",
    "property::Write": "overlaps",
    "property::Candidates": "exclusive_data",
    "lookup": "nullish is_object stack_flags",
    "lookup::Read": "data",
    "lookup::Entry": "is_data is_error_stack",
    "lookup::Memory": ("check_key_base stored_entry local lookup_holder part member_value "
                       "accessor data_value own_data read property_read"),
    "decimal": "array_index lower decimal_step",
    "transfer": ("forwarded factor factor_lookup incremental schedule ratchet reported "
                 "extend_summary exact_image history_bound"),
    "transfer::Input": "exact membership",
    "transfer::Offer": "discharge",
    "transfer::Descriptors": "new insert exported",
    "transfer::Row": "new admit broadcast contributions",
    "scan::Scan": "new probe step exact",
    "scan::Position": "index",
    "events::Fact": "key unique",
    "events::Point": "reader",
    "dense": "materialize",
    "subscriptions": "retained",
    "subscriptions::Memo": "clear",
    "subscriptions::Dependency": "wake",
    "subscriptions::Subscriptions": "row reader finish_evaluation subscribe mark record",
    "execution::Delivery": "threshold include can_change join",
    "laws": "strict join_laws extend",
    "join::Monotone": "advance is_subset_of",
    "core::option::Option": "join ordered",
    "absence::Absence": "join admits_null admits_undefined",
    "shape::RegexShape": "join",
    "form": "initial_forms",
    "form::Form": "is_array",
    "records": "field_index paired_records join_records lift_fields projection",
    "fields": "with_absences",
    "fields::Storage": "field_storage",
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
    command, version = tool
    if mode:
        command = [*command, "--cfg", mode]
    with tempfile.TemporaryDirectory() as logs:
        options = ["--log", "vir-simple", "--log", "vir-option=compact+no_span+no_type", "--log-dir", logs]
        if not mutations:
            options = []
        run = subprocess.run([*command, *options, "proofs/verify.rs"], cwd=root,
                             text=True, capture_output=True, timeout=300)
        if not run.stdout or (not rejection and run.returncode):
            raise ValueError(f"verifier failed\n{run.stderr}\n{run.stdout[:400]}")
        report = json.loads(run.stdout)
        result = report["verification-results"]
        if (report["verus"]["version"] != version or not result["is-verifying-entire-crate"]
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
        print(f"{result['verified']} verified, including {len(checked)} required targets")
    return fragments


if __name__ == "__main__":
    start = time.monotonic()
    verify(verifier(), ROOT)
    print(f"Proof wall time {time.monotonic() - start:.2f} s")
