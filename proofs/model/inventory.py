"""Print one model classification per pinned HIR variant and public Perry MIR op."""

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = "4e79645595e0be1a29b476090f5f1ba56be190d5"


def hir_directory():
    if len(sys.argv) > 1:
        return Path(sys.argv[1])
    checkouts = Path.home() / ".cargo/git/checkouts"
    matches = list(checkouts.glob(f"perry-*/{PIN[:7]}/crates/perry-hir/src/ir"))
    if len(matches) != 1:
        raise SystemExit("Pass the pinned crates/perry-hir/src/ir directory as the first argument.")
    return matches[0]


def variants(directory, name):
    text = (directory / f"{name.lower()}.rs").read_text()
    body = text.split(f"pub enum {name} {{", 1)[1].split("\n}", 1)[0]
    return set(re.findall(r"^    ([A-Z]\w*)\b", body, re.MULTILINE))


def coverage():
    cases = {}
    for line in (HERE / "COVERAGE.md").read_text().splitlines():
        if not line.startswith(("| Direct", "| Derived")):
            continue
        _, case, expr, stmt, mir, _, _ = line.split("|")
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
    for kind, names in groups.items():
        gaps = 0
        for name in sorted(names):
            case = cases.pop((kind, name), "Gap")
            gaps += case == "Gap"
            print(f"{kind}\t{name}\t{case}")
        print(f"{kind}  {len(names)} names, {gaps} without a model row", file=sys.stderr)
    if cases:
        raise SystemExit(f"Stale model rows for {sorted(cases)}")
    if [len(names) for names in groups.values()] != [625, 18, 81]:
        raise SystemExit("Inventory changed. Reconcile the new names before updating the baseline.")


if __name__ == "__main__":
    main()
