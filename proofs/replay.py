"""Apply each control to its production file and compare the verifier's verdict with the record.

usage: replay.py [NAME ...]
"""
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERIFY = ["rust_verify", "--no-cheating", "--rlimit", "30", "--edition=2024", "--crate-type", "lib", "proofs/verify.rs"]
MASKS = {"work": "ignore_work", "space": "ignore_space"}


def verifies(*flags):
    result = subprocess.run([*VERIFY, *flags], cwd=ROOT, capture_output=True, text=True)
    verdict = next((line for line in result.stdout.splitlines() if "verification results::" in line), None)
    if verdict is None:
        sys.exit(f"the verifier did not reach verification:\n{result.stderr[-2000:]}")
    return verdict.endswith(" 0 errors")


def replay(control):
    path = ROOT / control["file"]
    source = path.read_text()
    if source.count(control["find"]) != 1:
        return "does not apply"
    try:
        path.write_text(source.replace(control["find"], control["replace"]))
        if verifies():
            return "accepted"
        for cost, flag in MASKS.items():
            if verifies("--cfg", flag) != (cost == control["obligation"]):
                return f"unexpected verdict without {cost} obligations"
    finally:
        path.write_text(source)
    return "rejected"


names = set(sys.argv[1:])
controls = tomllib.loads((ROOT / "proofs/controls.toml").read_text())["control"]
if not verifies():
    sys.exit("the unchanged sources do not verify")
failed = False
for control in controls:
    if names and control["name"] not in names:
        continue
    outcome = replay(control)
    failed |= outcome != "rejected"
    print(control["family"], control["obligation"], control["name"], outcome, sep="\t", flush=True)
sys.exit(failed)
