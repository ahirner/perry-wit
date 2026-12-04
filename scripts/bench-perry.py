"""Run Perry benchmarks in Node and Wasmtime."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import signal
import statistics
import subprocess
import sys
import time


RUNS = 3
TIMEOUT = 60
COMPILE_TIMEOUT = 180
EFFECT_OUTPUTS = {
    "effect": "construct2000=2000 decode20000=20000 ok=20000",
    "effect-equivalence": "comparisons=20000 matches=2857",
}
WASMTIME_FLAGS = ["-C", "cache=n", "-S", "p3=y", "-W", "component-model-async=y"]


def execute(command, directory, log, timeout=TIMEOUT):
    def expired(*_):
        raise TimeoutError

    timed_out = False
    with log.with_suffix(".stdout").open("w") as stdout, log.with_suffix(".stderr").open("w") as stderr:
        with subprocess.Popen(command, cwd=directory, stdout=stdout, stderr=stderr, start_new_session=True) as process:
            previous = signal.signal(signal.SIGALRM, expired)
            signal.setitimer(signal.ITIMER_REAL, timeout)
            try:
                _, status, usage = os.wait4(process.pid, 0)
            except TimeoutError:
                timed_out = True
                os.killpg(process.pid, signal.SIGKILL)
                _, status, usage = os.wait4(process.pid, 0)
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                signal.signal(signal.SIGALRM, previous)
            process.returncode = os.waitstatus_to_exitcode(status)
    stdout = log.with_suffix(".stdout").read_text(errors="replace")
    stderr = log.with_suffix(".stderr").read_text(errors="replace")
    if timed_out:
        raise RuntimeError(f"timed out after {timeout}s\n{stderr}")
    if process.returncode:
        reason = f"signal {signal.Signals(-process.returncode).name}" if process.returncode < 0 else f"exit {process.returncode}"
        raise RuntimeError(f"{reason}\n{stderr or stdout}")
    if any(line.startswith("ERROR:") for line in stdout.splitlines()):
        raise RuntimeError(stdout)
    peak_rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return stdout, peak_rss


def markdown(report):
    counts = ", ".join(f"{count} {status}" for status, count in sorted(Counter(row["status"] for row in report["results"]).items()))
    lines = ["## Upstream benchmarks", "",
             f"Perry `{report['revision']}` · Effect `{report['effect_version']}` · Node `{report['node']}` · `{report['wasmtime']}`.", "",
             f"{len(report['results'])}/{report['selected']} benchmarks attempted. {counts}.", "",
             f"Times are medians of {RUNS} fresh processes. The `compare.sh --full` suite uses upstream internal timings, warmups and stdout verification. Effect workloads use wall-clock time including process startup and check every sample against its expected counts. **W/N < 1 favors Wasmtime**. Ratios require matching outputs and positive timings in every sample. Peak RSS is the maximum whole-process memory in MiB, including runtime/JIT. Compilation has a {COMPILE_TIMEOUT}s timeout. Each execution has a {TIMEOUT}s timeout. An engine stops after its first failure. Summary rows aggregate available values in each column.", "",
             "| Benchmark | Status | Node ms | Wasmtime ms | W/N | Node MiB | Wasmtime MiB |",
             "| --- | --- | ---: | ---: | ---: | ---: | ---: |"]
    table = []
    for row in report["results"]:
        times = row.get("median_ms", {})
        memory = row.get("peak_rss_bytes", {})
        values = [times.get("node"), times.get("wasmtime"), row.get("ratio"),
                  *[memory[runtime] / 2**20 if runtime in memory else None for runtime in ("node", "wasmtime")]]
        status = row["status"] + (f" ({', '.join(row['errors'])})" if row.get("errors") else "")
        table.append((row["benchmark"], status, values))
    columns = [[value for value in column if value is not None] for column in zip(*(values for _, _, values in table))]
    passed = sum(row["status"] == "pass" for row in report["results"])
    for label, aggregate in (("mean", statistics.mean), ("median", statistics.median)):
        status = f"{passed} / {report['selected']} pass" if label == "mean" else "—"
        table.append((f"**{label}**", status, [aggregate(column) if column else None for column in columns]))
    for benchmark, status, values in table:
        cells = [f"{value:.{2 if index < 3 else 1}f}" if value is not None else "—" for index, value in enumerate(values)]
        lines.append("| " + " | ".join([benchmark, status, *cells]) + " |")
    for row in report["results"]:
        if row.get("reason"):
            lines.extend(["", f"<details><summary>{row['benchmark']}: {row['status']}</summary>", "",
                          "```text", row["reason"].replace("```", "'''"), "```", "", "</details>"])
    return "\n".join(lines) + "\n"


def main():
    benchmarks = Path(os.environ["BENCH_PERRY_SOURCE"]) / "benchmarks"
    sys.path.insert(0, str(benchmarks))
    from benchmark_time import extract_time_ms
    from verify_benchmark_output import compare_stdout_files

    selection = re.search(r'elif \[\[ \$FULL_MODE -eq 1 \]\]; then\s*(?:#[^\n]*\n\s*)*BENCHMARKS="([^"]+)"',
                          (benchmarks / "compare.sh").read_text())
    if selection is None:
        raise RuntimeError("cannot read the official full suite from upstream compare.sh")
    bundles = Path(os.environ["BENCH_PERRY_EFFECT"])
    entries = [benchmarks / "suite" / name for name in selection[1].split()]
    entries.extend(bundles / f"{name}.ts" for name in EFFECT_OUTPUTS)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", choices=[entry.stem for entry in entries], help="run the named benchmarks")
    args = parser.parse_args()
    selected = [entry for entry in entries if args.only is None or entry.stem in args.only]
    output = Path("artifacts/bench-perry").resolve()
    output.mkdir(parents=True, exist_ok=True)
    wit = output / "wit"
    wit.mkdir(exist_ok=True)
    (wit / "world.wit").write_text("package perry:benchmark; world benchmark { include wasi:cli/command@0.3.0; }\n")
    report = {
        "revision": os.environ["BENCH_PERRY_REVISION"],
        "effect_version": os.environ["BENCH_PERRY_EFFECT_VERSION"],
        "runs": RUNS,
        "selected": len(selected),
        "timeout_seconds": TIMEOUT,
        "compile_timeout_seconds": COMPILE_TIMEOUT,
        "results": [],
    }
    for runtime in ("node", "wasmtime"):
        version, _ = execute([runtime, "--version"], output, output / runtime)
        report[runtime] = version.strip()
    print(f"Perry benchmarks: {benchmarks}\nResults: {output}", flush=True)
    for entry in selected:
        name = entry.stem
        directory = output / name
        directory.mkdir(parents=True, exist_ok=True)
        row = {"benchmark": name, "samples": {"node": [], "wasmtime": []}}
        errors = {}
        try:
            started = time.monotonic()
            execute(["perry-wit", str(entry), "--wit", str(wit), "--world", "benchmark", "-o", "benchmark.wasm"],
                    directory, directory / "compile", COMPILE_TIMEOUT)
            if name in EFFECT_OUTPUTS:
                row["compile_ms"] = (time.monotonic() - started) * 1000
                row["component_bytes"] = (directory / "benchmark.wasm").stat().st_size
        except (RuntimeError, OSError) as error:
            errors["compile"] = str(error)
        if name in EFFECT_OUTPUTS and "compile" not in errors:
            try:
                execute(["wasmtime", "compile", *WASMTIME_FLAGS, "benchmark.wasm", "-o", "benchmark.cwasm"],
                        directory, directory / "precompile", COMPILE_TIMEOUT)
                row["samples"]["precompiled"] = []
            except (RuntimeError, OSError) as error:
                errors["precompiled"] = str(error)
        for run in range(1, RUNS + 1):
            order = ["node", "wasmtime"] if run % 2 else ["wasmtime", "node"]
            if "precompiled" in row["samples"]:
                order.append("precompiled")
            for runtime in order:
                if runtime in errors or (runtime == "wasmtime" and "compile" in errors):
                    continue
                try:
                    command = (["node", str(entry)] if runtime == "node" else
                               ["wasmtime", "run", *WASMTIME_FLAGS, "benchmark.wasm"])
                    if runtime == "precompiled":
                        command = ["wasmtime", "run", *WASMTIME_FLAGS, "--allow-precompiled", "benchmark.cwasm"]
                    start = time.monotonic()
                    stdout, peak_rss = execute(command, directory, directory / f"{runtime}-{run}")
                    if name in EFFECT_OUTPUTS:
                        elapsed_ms = (time.monotonic() - start) * 1000
                        if stdout.strip() != EFFECT_OUTPUTS[name]:
                            raise ValueError(f"expected {EFFECT_OUTPUTS[name]!r}, got {stdout.strip()!r}")
                        row["output"] = stdout.strip()
                    else:
                        elapsed_ms = extract_time_ms(name, stdout)
                    row["samples"][runtime].append({"elapsed_ms": elapsed_ms, "peak_rss_bytes": peak_rss})
                except (RuntimeError, ValueError, OSError) as error:
                    errors[runtime] = str(error)
            if not errors and name not in EFFECT_OUTPUTS:
                row["verification"] = compare_stdout_files(expected_path=directory / f"node-{run}.stdout",
                                                           actual_path=directory / f"wasmtime-{run}.stdout", benchmark=name)
                if row["verification"]["status"] != "pass":
                    errors["verify"] = row["verification"]["reason"]
                    break
        for runtime, samples in row["samples"].items():
            if samples:
                row.setdefault("median_ms", {})[runtime] = statistics.median(sample["elapsed_ms"] for sample in samples)
                row.setdefault("peak_rss_bytes", {})[runtime] = max(sample["peak_rss_bytes"] for sample in samples)
        row["status"] = "pass"
        if not errors and all(sample["elapsed_ms"] > 0 for samples in row["samples"].values() for sample in samples):
            row["ratio"] = row["median_ms"]["wasmtime"] / row["median_ms"]["node"]
        if errors:
            row.update(status="failed", errors=errors, reason="\n\n".join(f"{stage}: {reason}" for stage, reason in errors.items()))
        report["results"].append(row)
        (output / "results.json").write_text(json.dumps(report, indent=2) + "\n")
        (output / "summary.md").write_text(markdown(report))
        print(f"{name:42} {row['status']:20}", row.get("reason", "").partition("\n")[0], flush=True)
    return int(any(row["status"] != "pass" for row in report["results"]))


if __name__ == "__main__":
    raise SystemExit(main())
