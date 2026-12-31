#!/usr/bin/env python3
"""scripts/mutate.py [--accepted] [--jobs N] [FILE...]

Verifies defective copies of the checked files, or of the given ones: the mutants of cargo-mutants
and the defects in proofs/defects.toml. Each named defect must break its contract.
Generated survivors must appear in proofs/accepted.txt. With --accepted, judge the
listed mutants and drop those that disappeared or now fail a postcondition.

One Verus run carries a mutant in every function, because a body can only break its own proof.
"""
import argparse
import collections
import concurrent.futures
import itertools
import json
import os
import pathlib
import queue
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
ACCEPTED = ROOT / "proofs/accepted.txt"
TREES = ("proofs", "crates", "runtime", "src")
MODULES = {"json/tags": "json"}
JOBS = max(1, os.cpu_count() // 2)
VERUS = "rust_verify --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs --error-format=json"
UNDECIDED = "esource limit"

# `shared` marks a definition that specifications read, so that it can break proofs elsewhere.
Mutant = collections.namedtuple("Mutant", "key file first last start end text shared contract", defaults=[None])


def sources():
    for tree in TREES:
        for directory, directories, files in os.walk(ROOT / tree):
            directories[:] = [name for name in directories if name != "target"]
            yield from (pathlib.Path(directory, file) for file in files if file.endswith(".rs"))


def checked_files():
    production = (path for path in sources() if ROOT / "proofs" not in path.parents)
    return sorted(str(path.relative_to(ROOT)) for path in production if "verus_keep_ghost" in path.read_text())


def generated(files):
    seen = collections.Counter()
    for workspace in (".", "runtime"):
        inside = [file for file in files if file.startswith("runtime/") == (workspace == "runtime")]
        if not inside:
            continue
        selected = [arg for file in inside for arg in ("-f", os.path.relpath(file, workspace))]
        command = ["cargo", "mutants", "--manifest-path", f"{workspace}/Cargo.toml", "--workspace", "--list", "--json"]
        listed = subprocess.run(command + selected, cwd=ROOT, capture_output=True, text=True, check=True)
        for found in json.loads(listed.stdout):
            file = os.path.normpath(f"{workspace}/{found['file']}")
            lines = (ROOT / file).read_text().split("\n")
            starts = list(itertools.accumulate((len(line) + 1 for line in lines), initial=0))
            start, end = (starts[at["line"] - 1] + at["column"] - 1 for at in (found["span"]["start"], found["span"]["end"]))
            scope = (found["function"] or found)["span"]
            first, last = scope["start"]["line"], scope["end"]["line"]
            while lines[first - 2].lstrip().startswith(("#[", "//")):
                first -= 1
            what = f"{file}: {found['name'].split(': ', 1)[1]}"
            seen[what] += 1
            shared = found["function"] is None or "dual_spec" in "".join(lines[first - 1 : last])
            yield Mutant(f"{what} #{seen[what]}", file, first, last, start, end, found["replacement"], shared)


def past_defects(files=None):
    for name, defect in tomllib.loads((ROOT / "proofs/defects.toml").read_text()).items():
        file, correct = defect["file"], defect["correct"]
        if files is not None and file not in files:
            continue
        text = (ROOT / file).read_text()
        if text.count(correct) != 1:
            sys.exit(f"{file} contains the correct text {text.count(correct)} times: {name}")
        start = text.index(correct)
        line = text.count("\n", 0, start) + 1
        # A shared definition can be checked at its consumer.
        if "contract" in defect:
            target = f"fn {defect['contract']}("
            if text.count(target) != 1:
                sys.exit(f"{name} must identify exactly one contract in {file}")
            owner = text.index(target)
        else:
            owner = text.rindex("fn ", 0, start)
        contract = text.count("\n", 0, owner) + 1
        yield Mutant(name, file, line, line, start, start + len(correct), defect["defective"], True, contract)


def batches(mutants):
    functions = collections.defaultdict(list)
    for mutant in mutants:
        functions[mutant.file, mutant.first].append(mutant)
    for group in functions.values():
        if group[0].shared:
            yield from ([mutant] for mutant in group)
    rows = itertools.zip_longest(*(group for group in functions.values() if not group[0].shared))
    yield from ([mutant for mutant in row if mutant] for row in rows)


def apply(copy, batch):
    """Writes the mutants into the copy and returns where each function and its mutation then are."""
    placed = {}
    for file, group in itertools.groupby(sorted(batch, key=lambda m: (m.file, m.start)), lambda m: m.file):
        text, pieces, position, shift = (ROOT / file).read_text(), [], 0, 0
        for mutant in group:
            pieces += [text[position : mutant.start], mutant.text]
            position = mutant.end
            grown = mutant.text.count("\n") - text[mutant.start : mutant.end].count("\n")
            line = text.count("\n", 0, mutant.start) + 1 + shift
            placed[mutant] = range(mutant.first + shift, mutant.last + shift + grown + 1), line
            shift += grown
        (copy / file).write_text("".join(pieces) + text[position:])
    return placed


def written(span):
    """Follows a span inside a macro to the call in the source."""
    while span["expansion"]:
        span = span["expansion"]["span"] | {"label": span["label"]}
    return span


def source(span):
    return os.path.normpath(f"proofs/{span['file_name'].removeprefix('proofs/')}")


def rejects(mutant, error):
    if "postcondition not satisfied" not in error["message"]:
        return False
    if mutant.contract is None:
        return True
    spans = {s["label"]: s for s in error["spans"] if source(s) == mutant.file}
    clause = spans.get("failed this postcondition")
    end = spans.get("at the end of the function body") or spans.get("at this exit")
    if not clause or not end or not clause["line_start"] <= mutant.contract <= end["line_end"]:
        return False
    return "at this exit" not in spans or mutant.first <= end["line_end"]


def judge(copy, batch, everywhere=False):
    placed = apply(copy, batch)
    modules = {MODULES.get(file[:-3].split("/", file.count("/") - 1)[-1], pathlib.Path(file).stem) for file in {m.file for m in batch}}
    only = [] if everywhere else [arg for module in sorted(modules) for arg in ("--verify-only-module", module)]
    run = subprocess.run(VERUS.split() + only, cwd=copy, capture_output=True, text=True)
    for file in {mutant.file for mutant in batch}:
        shutil.copyfile(ROOT / file, copy / file)
    output = run.stdout + run.stderr
    reports = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
    errors = [report | {"spans": list(map(written, report["spans"]))} for report in reports if report["level"] == "error" and report["spans"]]
    verdicts = {}
    for mutant in batch:
        function, line = placed[mutant]

        def near(span):
            return source(span) == mutant.file and span["line_start"] in function

        def unreached(span):
            return near(span) and span["label"] == "at this exit" and span["line_end"] < line

        own = [error for error in errors if mutant.shared or any(map(near, error["spans"]))]
        failed = [error for error in own if not any(map(unreached, error["spans"])) and UNDECIDED not in error["message"]]
        if "verification results::" not in output:
            if own:
                verdicts[mutant] = "invalid"
        elif any(rejects(mutant, error) for error in failed):
            verdicts[mutant] = "rejected"
        else:
            verdicts[mutant] = "broken" if failed else "accepted"
    rest = [mutant for mutant in batch if mutant not in verdicts]
    if rest and not verdicts:
        if len(rest) == 1:
            sys.exit(f"Verus reports no location for {rest[0].key}\n{output[-2000:]}")
        half = len(rest) // 2
        return judge(copy, rest[:half]) | judge(copy, rest[half:])
    if batch[0].shared and not everywhere and not {"rejected", "invalid"} & set(verdicts.values()):
        return judge(copy, batch, everywhere=True)
    return verdicts | (judge(copy, rest) if rest else {})


def verdicts(mutants, jobs):
    with tempfile.TemporaryDirectory() as directory, concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        copies = queue.Queue()
        for index in range(jobs):
            for source in sources():
                target = pathlib.Path(directory, str(index), source.relative_to(ROOT))
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
            copies.put(pathlib.Path(directory, str(index)))

        def check(batch):
            copy = copies.get()
            try:
                return judge(copy, batch)
            finally:
                copies.put(copy)

        return {mutant.key: verdict for judged in pool.map(check, batches(mutants)) for mutant, verdict in judged.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", metavar="FILE")
    parser.add_argument("--accepted", action="store_true")
    parser.add_argument("--jobs", type=int, default=JOBS)
    options = parser.parse_args()
    files = [os.path.relpath(file, ROOT) for file in options.files] or checked_files()
    listed = ACCEPTED.read_text().splitlines()
    mutants = [mutant for mutant in generated(files) if (mutant.key in listed) == options.accepted]
    defects = [] if options.accepted else list(past_defects(files if options.files else None))
    judged = verdicts(mutants + defects, options.jobs)
    print(*(f"{count} {verdict}" for verdict, count in sorted(collections.Counter(judged.values()).items())), sep=", ")
    if options.accepted:
        checked = set(files)
        kept = (key for key in listed if key.partition(": ")[0] not in checked or judged.get(key) not in (None, "rejected"))
        ACCEPTED.write_text("".join(f"{key}\n" for key in kept))
        return 0
    survivors = [m.key for m in mutants if judged[m.key] == "accepted"]
    for defect in defects:
        if judged[defect.key] != "rejected":
            survivors.append(f"{defect.key} ({judged[defect.key]}, expected a failed postcondition)")
    for key in sorted(survivors):
        print(key)
    return int(bool(survivors))


if __name__ == "__main__":
    sys.exit(main())
