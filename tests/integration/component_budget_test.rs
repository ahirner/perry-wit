//! Small-component and core-module size budgets and initial-memory limits.
use anyhow::{Context, Result};
use perry_wit::compile_for_world;
use wasmparser::{Parser, Payload};

#[test]
fn small_components_preserve_size_and_initial_memory() -> Result<()> {
    let mut resolve = wit_parser::Resolve::default();
    let package = resolve.push_str(
        "world.wit",
        "package perry:baseline; world baseline { export run: func(input: string) -> string; }",
    )?;
    let world = resolve.select_world(&[package], Some("baseline"))?;
    for (name, source, max_bytes) in [
        (
            "identity",
            "export function run(input: string) { return input; }",
            3123,
        ),
        (
            "discarded-code-unit",
            "export function run(input: string) { input.charCodeAt(0); return input; }",
            3123,
        ),
        (
            "append",
            "export function run(input: string) { return \"TASK_PROCESSED: \" + input; }",
            3522,
        ),
        // The README quotes this bound.
        (
            "trim",
            "export function run(input: string) { return input.trim(); }",
            6 * 1024,
        ),
    ] {
        let compiled = compile_for_world(source, name, &resolve, world, true)?;
        let bytes = compiled
            .component
            .context("compiler emitted no component")?
            .stripped
            .len() as u64;
        assert!(
            bytes <= max_bytes,
            "{name}: {bytes} bytes exceeds {max_bytes}-byte limit"
        );
        let mut memories = 0;
        for section in Parser::new(0).parse_all(&compiled.core) {
            if let Payload::MemorySection(section) = section? {
                for memory in section {
                    memories += 1;
                    assert_eq!(
                        memory?.initial, 1,
                        "{name}: initial memory must be one page"
                    );
                }
            }
        }
        assert_eq!(memories, 1, "{name}: one linear memory");
    }
    // The README and homepage quote the exact size of an integer `add` component.
    let package = resolve.push_str(
        "add.wit",
        "package example:add; world adder { export add: func(a: s32, b: s32) -> s32; }",
    )?;
    let world = resolve.select_world(&[package], Some("adder"))?;
    let source = "export function add(a: number, b: number) { return a + b; }";
    let compiled = compile_for_world(source, "add", &resolve, world, true)?;
    let bytes = compiled
        .component
        .context("compiler emitted no component")?
        .stripped
        .len();
    for (file, text, claim) in [
        (
            "README.md",
            include_str!("../../README.md"),
            format!(
                "An integer `add` export compiles to {bytes} bytes, and a string `trim` export stays under 6 KiB."
            ),
        ),
        (
            "js/site/index.html",
            include_str!("../../js/site/index.html"),
            format!("fits in {bytes} bytes"),
        ),
    ] {
        assert!(text.contains(&claim), "{file} must state \"{claim}\"");
    }
    // Core modules link only the runtime helpers a program reaches.
    for (name, source, max_core_bytes) in [
        (
            "plain-date",
            "export function check() { const d = Temporal.PlainDate.from('2024-02-29').subtract({ days: 1 }); return d.day; }",
            24_576,
        ),
        (
            "trim",
            "export function check(s: string) { return s.trim(); }",
            6_144,
        ),
        // Importing only types of a built-in module does not evaluate it.
        (
            "trim-typed",
            "import type { Buffer } from 'node:buffer'; import { type StringDecoder } from 'node:string_decoder'; \
             export function check(s: string) { return s.trim(); }",
            6_144,
        ),
    ] {
        let bytes = perry_wit::compile_core(source, name)?.len();
        assert!(
            bytes < max_core_bytes,
            "{name}: {bytes} bytes exceeds {max_core_bytes}-byte limit"
        );
    }
    Ok(())
}

/// An oversized function goes to the Wasm engine in parts: a loop over a 200-case `switch`
/// inside `try`, whose cases throw or update a loop variable, keeps its result while no compiled
/// function holds more than a fifth of the code.
#[test]
fn oversized_functions_split_into_parts_with_their_behavior() -> Result<()> {
    let cases: String = (0..200)
        .map(|k| {
            if k % 25 == 24 {
                format!("case {k}: if (acc >= 0) throw new Error('case'); acc += 1; break;\n")
            } else {
                format!(
                    "case {k}: acc = (acc * 31 + {k}) % 1000003; acc = (acc + table[{k}]) % 1000003; \
                     acc = (acc * 3 + table[{k} + 1]) % 1000003; acc = (acc + table[{k} * 2]) % 1000003; break;\n"
                )
            }
        })
        .collect();
    let source = format!(
        "const table: number[] = [];
for (let k = 0; k < 400; k++) table.push(k * 7 % 13);
function run__part0(n: number): number {{ return n <= 0 ? 1 : run__part0(n - 1); }}
export function run(n: number): number {{
  let acc = run__part0(n % 3);
  for (let i = 0; i < n; i++) {{
    try {{ switch (i % 200) {{ {cases} }} }}
    catch (e) {{ acc = (acc + 7) % 1000003; }}
  }}
  return acc;
}}"
    );
    let wasm = perry_wit::compile_core(&source, "oversized.ts")?;
    let mut bodies = Vec::new();
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CodeSectionEntry(body) = payload? {
            bodies.push(body.range().end - body.range().start);
        }
    }
    let total: u64 = bodies.iter().sum();
    let largest = bodies.iter().copied().max().unwrap_or(total);
    assert!(
        largest * 5 < total,
        "largest function body {largest} of {total} bytes"
    );
    let table = |k: i64| k * 7 % 13;
    let mut acc = 1i64;
    for i in 0..900 {
        let k = i % 200;
        acc = if k % 25 == 24 {
            (acc + 7) % 1_000_003
        } else {
            let acc = (acc * 31 + k) % 1_000_003;
            let acc = (acc + table(k)) % 1_000_003;
            let acc = (acc * 3 + table(k + 1)) % 1_000_003;
            (acc + table(k * 2)) % 1_000_003
        };
    }
    let mut program = crate::core_program::Program::from_wasm(wasm);
    assert_eq!(
        program.outcome("run", &[wasmtime::Val::F64(900f64.to_bits())]),
        (acc as f64, 0)
    );
    Ok(())
}
