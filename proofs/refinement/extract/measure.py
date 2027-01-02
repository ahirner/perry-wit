#!/usr/bin/env python3
"""Collect conformance and integration builds in a temporary workspace, then measure the verified validator."""

import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
OUTPUT = ROOT / "target/refinement"


def instrument(workspace):
    for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "build.rs"):
        shutil.copy(ROOT / name, workspace)
    # Keep instrumented executables out of target/debug even with a shared target directory.
    with (workspace / "Cargo.toml").open("a") as manifest:
        manifest.write('\n[profile.capture]\ninherits = "dev"\ndebug = false\n')
    for name in ("src", "tests", "examples", "wit", "runtime", "js", "template", "proofs"):
        (workspace / name).symlink_to(ROOT / name, target_is_directory=True)
    shutil.copytree(ROOT / "crates", workspace / "crates")
    frontend = workspace / "crates/perry-frontend"
    manifest = frontend / "Cargo.toml"
    # The extractor uses the same pliron-control dependency as the frontend tests.
    manifest.write_text(
        manifest.read_text().replace("[dev-dependencies]\npliron-control", "pliron-control")
    )
    lib = frontend / "src/lib.rs"
    source = lib.read_text()
    start = "    let perry_input::Program {"
    if source.count(start) != 1:
        raise RuntimeError("expected one frontend preparation site")
    hook = "    translation::record(perry_input::prepare(source, identity, sources, types, world), types);\n"
    lib.write_text(source.replace(start, hook + start) + """
#[allow(dead_code, unused_imports)]
#[path = "../../../proofs/refinement/extract/mod.rs"]
mod translation;
""")


def collect(workspace, env, suite, command, *args):
    directory = workspace / "inputs" / suite
    directory.mkdir(parents=True)
    start = time.monotonic()
    subprocess.run(
        ["cargo", command, "--profile", "capture", "--locked", *args],
        cwd=workspace,
        env=dict(env, PERRY_VALIDATE_INPUTS=str(directory)),
        check=True,
    )
    if not any(directory.iterdir()):
        sys.exit(f"No {suite} inputs captured")
    print(f"{suite} build, execution and capture took {time.monotonic() - start:.2f} s", flush=True)


def main():
    validator = OUTPUT / "validate"
    if not validator.is_file():
        sys.exit("Run scripts/check.sh witnesses first")
    with tempfile.TemporaryDirectory(dir=OUTPUT) as temp:
        workspace = Path(temp)
        instrument(workspace)
        env = dict(os.environ, CARGO_TARGET_DIR=str(ROOT / "target"))
        if "PERRY_VALIDATE_CORPUS" in env:
            env["PERRY_VALIDATE_CORPUS"] = str(Path(env["PERRY_VALIDATE_CORPUS"]).resolve())
        collect(workspace, env, "conformance", "run", "-p", "perry-conformance", "--", "check")
        collect(
            workspace, env, "integration",
            "test", "-p", "perry-wit", "--test", "integration", "--", "--quiet",
        )
        env.update(
            PERRY_VALIDATE_INPUTS=str(workspace / "inputs"),
            PERRY_VALIDATOR=str(Path(__file__).resolve()),
            PERRY_MEASURE_VALIDATOR=str(validator),
        )
        subprocess.run(
            ["cargo", "test", "--locked", "-p", "perry-frontend", "--lib",
             "translation::measure", "--", "--ignored", "--nocapture"],
            cwd=ROOT, env=env, check=True,
        )


if __name__ == "__main__":
    if validator := os.environ.get("PERRY_MEASURE_VALIDATOR"):
        # This process has exactly one child. Its RSS excludes Cargo and the test runner.
        result = subprocess.run([validator])
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        kib = peak / 1024 if sys.platform == "darwin" else peak
        print(f"Peak validator RSS {kib / 1024:.2f} MiB", file=sys.stderr)
        sys.exit(result.returncode)
    main()
