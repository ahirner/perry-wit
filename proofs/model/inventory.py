"""Print one model classification per pinned HIR variant and public Perry MIR op."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = "4e79645595e0be1a29b476090f5f1ba56be190d5"


def hir_directory():
    if len(sys.argv) > 1:
        return Path(sys.argv[1])
    path = subprocess.check_output(
        ["nix", "build", "--no-link", "--print-out-paths", ".#perry-hir"], cwd=ROOT, text=True
    )
    return Path(path.strip())


def variants(directory, name):
    text = (directory / f"{name.lower()}.rs").read_text()
    body = text.split(f"pub enum {name} {{", 1)[1].split("\n}", 1)[0]
    return set(re.findall(r"^    ([A-Z]\w*)\b", body, re.MULTILINE))


def coverage():
    cases = {}
    for line in (HERE / "COVERAGE.md").read_text().splitlines():
        if not line.startswith(("| Direct", "| Derived")):
            continue
        _, case, expr, stmt, mir, rules, _ = line.split("|")
        links = re.findall(r"\[`(\w+)`\]\(([\w/]+\.rs)\)", rules)
        if not links or rules.count("`") != 2 * len(links):
            raise SystemExit(f"Link each rule in {case.strip()} to its Verus file.")
        for symbol, source in links:
            text = (HERE / source).read_text()
            if not re.search(rf"^\s*(?:pub )?(?:open )?(?:spec|proof) fn {symbol}\b", text, re.MULTILINE):
                raise SystemExit(f"Missing Verus rule {symbol} in {source}")
        for kind, names in (("Expr", expr), ("Stmt", stmt), ("MIR", mir)):
            for name in names.split():
                key = (kind, name)
                if key in cases:
                    raise SystemExit(f"Duplicate row for {key}")
                cases[key] = case.strip()
    return cases


def main():
    directory = hir_directory()
    lock = (ROOT / "Cargo.lock").read_text().split('name = "perry-hir"', 1)[1].split("[[package]]", 1)[0]
    if PIN not in lock:
        raise SystemExit("Review HIR coverage for the new dependency revision.")
    public = (ROOT / "crates/perry-mir/src/lib.rs").read_text()
    groups = {
        "Expr": variants(directory, "Expr"),
        "Stmt": variants(directory, "Stmt"),
        "MIR": set(re.findall(r"\b[A-Z]\w+Op\b", public)),
    }
    cases = coverage()
    inventory = sha256()
    for kind, names in groups.items():
        gaps = 0
        for name in sorted(names):
            inventory.update(f"{kind} {name}\n".encode())
            case = cases.pop((kind, name), "Gap")
            gaps += case == "Gap"
            print(f"{kind}\t{name}\t{case}")
        print(f"{kind}  {len(names)} names, {gaps} without a model row", file=sys.stderr)
    if cases:
        raise SystemExit(f"Stale model rows for {sorted(cases)}")
    if inventory.hexdigest() != "5f7794c3e7bc58eb8723d15fb3b5d04c7a33f58e8b16ecd0e5b21c405a514a9a":
        raise SystemExit(f"Review changed inventory before accepting {inventory.hexdigest()}.")


if __name__ == "__main__":
    main()
