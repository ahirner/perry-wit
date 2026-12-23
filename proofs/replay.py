"""Replay verifier controls or check execution against Node and integration tests.

usage: replay.py [--execution] [NAME ...]

--execution accepts program stems and execution control names.
"""
import subprocess
import sys
import tomllib
from pathlib import Path
from tempfile import TemporaryDirectory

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


def agrees_with_node(source):
    with TemporaryDirectory() as work:
        expected = subprocess.check_output(["node", source], cwd=work)
        compile_case = [
            "cargo", "run", "--locked", "--release", "--quiet", "--manifest-path", ROOT / "Cargo.toml",
            "--", source, "--wit", ROOT / "wit", "-o", "case.wasm",
        ]
        subprocess.run(compile_case, cwd=work, stdout=subprocess.DEVNULL, check=True)
        run = ["wasmtime", "run", "-C", "cache=n", "-S", "p3=y", "-W", "component-model-async=y", "case.wasm"]
        actual = subprocess.run(run, cwd=work, stdout=subprocess.PIPE)
    if actual.returncode or actual.stdout != expected:
        print(f"{source.name}: Node {expected!r}, Wasm (exit {actual.returncode}) {actual.stdout!r}", file=sys.stderr)
        return False
    return True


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
controls = [c for c in controls if execution == ("test" in c)]
programs = sorted((ROOT / "proofs/violations").glob("*.ts")) if execution else []
unknown = names - {c["name"] for c in controls} - {p.stem for p in programs}
if unknown:
    sys.exit(f"Unknown cases for this mode: {', '.join(sorted(unknown))}")
if not execution and not verifies():
    sys.exit("the unchanged sources do not verify")
failed = False
for source in programs:
    if names and source.stem not in names:
        continue
    try:
        matched = agrees_with_node(source)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"{source.name}: {error}", file=sys.stderr)
        sys.exit(2)
    failed |= not matched
    print("program", "execution", source.stem, "matched" if matched else "mismatch", sep="\t", flush=True)
for control in controls:
    if names and control["name"] not in names:
        continue
    outcome = replay(control)
    failed |= outcome != "rejected"
    print(control["family"], control["obligation"], control["name"], outcome, sep="\t", flush=True)
sys.exit(failed)
