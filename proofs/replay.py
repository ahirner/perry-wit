"""Apply each control to its production file and compare the verdict with the record.

usage: replay.py [--execution] [NAME ...]

--execution runs the integration tests of the controls outside the proofs instead of the verifier.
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


def test_passes(name):
    command = ["cargo", "test", "--locked", "--test", "integration", "--", "--exact", name]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if "running 1 test" not in result.stdout:
        sys.exit(f"{name} did not run:\n{result.stderr[-2000:]}")
    return result.returncode == 0


def replay(control):
    path = ROOT / control["file"]
    source = path.read_text()
    if source.count(control["find"]) != 1:
        return "does not apply"
    try:
        path.write_text(source.replace(control["find"], control["replace"]))
        if "test" in control:
            return "accepted" if test_passes(control["test"]) else "rejected"
        if verifies():
            return "accepted"
        for cost, flag in MASKS.items():
            if verifies("--cfg", flag) != (cost == control["obligation"]):
                return f"unexpected verdict without {cost} obligations"
    finally:
        path.write_text(source)
    return "rejected"


execution = "--execution" in sys.argv
names = set(sys.argv[1:]) - {"--execution"}
controls = tomllib.loads((ROOT / "proofs/controls.toml").read_text())["control"]
if not execution and not verifies():
    sys.exit("the unchanged sources do not verify")
failed = False
for control in controls:
    if execution != ("test" in control) or names and control["name"] not in names:
        continue
    outcome = replay(control)
    failed |= outcome != "rejected"
    print(control["family"], control["obligation"], control["name"], outcome, sep="\t", flush=True)
sys.exit(failed)
