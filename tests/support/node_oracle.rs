use crate::core_program::Program;
use anyhow::{Context, Result, ensure};
use std::{fmt::Write, process::Command};
use wasmtime::Val;

pub(crate) fn run(source: &str) -> Result<String> {
    let script = tempfile::Builder::new().suffix(".mts").tempfile()?;
    std::fs::write(&script, source)?;
    let output = Command::new("node")
        .args(["--frozen-intrinsics", "--no-warnings"])
        .arg(script.path())
        .output()
        .context("Node oracle")?;
    ensure!(
        output.status.success(),
        "Node oracle exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).context("Node oracle stdout is not UTF-8")
}

/// Run the same numeric export calls in Node and a memory-checked Wasm instance.
pub(crate) fn assert_numbers(source: &str, cases: &[(&str, &[f64], f64)]) -> Result<()> {
    assert_exports("oracle.ts", source, cases)
}

pub(crate) fn assert_exports(
    file: &str,
    source: &str,
    cases: &[(&str, &[f64], f64)],
) -> Result<()> {
    let mut script = String::from(source);
    for (export, args, _) in cases {
        let args = serde_json::to_string(args)?;
        write!(script, "\nconsole.log({export}(...{args}));")?;
    }
    let stdout = run(&script)?;
    let mut lines = stdout.lines();
    let mut program = Program::checked(source, file);
    program.stress_collection(true);
    for (export, args, expected) in cases {
        let oracle = lines
            .next()
            .context("missing Node result")?
            .parse::<f64>()?;
        assert_eq!(oracle, *expected, "Node {export}({args:?})");
        let args: Vec<_> = args.iter().map(|value| Val::F64(value.to_bits())).collect();
        let (results, _) = program.call(export, &args);
        assert_eq!(
            results[0].f64(),
            Some(oracle),
            "Wasm {file} {export}({args:?}) {results:?}"
        );
        assert!(matches!(results.len(), 1 | 2), "{export}: {results:?}");
        if let Some(status) = results.get(1) {
            assert_eq!(status.unwrap_i32(), 0, "{export}: unexpected throw");
        }
    }
    ensure!(lines.next().is_none(), "unexpected Node output: {stdout}");
    Ok(())
}
