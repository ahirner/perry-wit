//! Embedding consumes explicit bytes; host files and ambient WIT cannot supply dependencies.
use crate::world::{program, wit};
use anyhow::Result;
use perry_wit::api::{self, Module, Options, Package, Program, Wit};

const WORLD: &str = "package test:bytes; world example { export run: func(n: f64) -> f64; }";

#[test]
fn raw_core_and_wit_core_have_distinct_boundaries() -> Result<()> {
    let input = program(
        "export function run(n: number) { return n; } export function extra() { return 7; }",
    );
    let raw = api::compile_core(&input)?;
    let full = api::compile(&input, &wit(WORLD), &Options::default())?;
    let core_only = api::compile(
        &input,
        &wit(WORLD),
        &Options {
            core_only: true,
            ..Default::default()
        },
    )?;
    assert_eq!(core_only.core, full.core);
    assert!(core_only.component.is_none());
    assert!(!core_only.allocation_report.is_empty());
    let component = full.component.unwrap();
    for bytes in [&component.bytes, &component.stripped] {
        wasmparser::Validator::new().validate_all(bytes)?;
    }
    let exports = |bytes: &[u8]| -> Result<Vec<String>> {
        let mut names = Vec::new();
        for payload in wasmparser::Parser::new(0).parse_all(bytes) {
            if let wasmparser::Payload::ExportSection(section) = payload? {
                for export in section {
                    names.push(export?.name.to_owned());
                }
            }
        }
        Ok(names)
    };
    assert!(exports(&raw)?.contains(&"extra".into()));
    assert!(!exports(&core_only.core)?.contains(&"extra".into()));
    let missing_err = api::compile(
        &input,
        &wit("package test:missing; world app { export missing: func(); }"),
        &Options {
            core_only: true,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert_ne!(
        missing_err.primary().kind(),
        perry_wit_diagnostics::ErrorKind::Internal,
        "{missing_err:#}"
    );
    Ok(())
}

#[test]
fn dependency_modules_require_unique_relative_identities_and_utf8() -> Result<()> {
    let mut input = program("export function run(n: number): number { return n; }");
    for name in ["", "../outside.ts", "/absolute.ts", "input.ts"] {
        input.modules = vec![Module {
            name: name.into(),
            contents: vec![],
        }];
        let err = api::compile_core(&input)
            .err()
            .unwrap_or_else(|| panic!("accepted {name:?}"));
        assert_eq!(
            err.primary().kind(),
            perry_wit_diagnostics::ErrorKind::InvalidInput,
            "{name:?}: {err:#}"
        );
    }
    input.modules = vec![Module {
        name: "other.ts".into(),
        contents: vec![255],
    }];
    let utf8_err = api::compile_core(&input).unwrap_err();
    assert_eq!(
        utf8_err.primary().kind(),
        perry_wit_diagnostics::ErrorKind::InvalidInput
    );
    assert!(format!("{utf8_err:#}").contains("other.ts is not UTF-8"));
    input.modules = vec![
        Module {
            name: "other.ts".into(),
            contents: vec![]
        };
        2
    ];
    let dup_err = api::compile_core(&input).unwrap_err();
    assert_eq!(dup_err.primary().code(), perry_wit::codes::INVALID_INPUT);
    assert!(format!("{dup_err:#}").contains("duplicate module identity"));
    Ok(())
}

#[test]
fn anonymous_content_matches_the_file_adapter() -> Result<()> {
    let source = "export function run(n: number) { return n * 2; }";
    let input = program(source);
    let compiled = api::compile(&input, &wit(WORLD), &Options::default())?;
    let core = api::compile_core(&input)?;
    assert_eq!(core, perry_wit::compile_core(source, "example.ts")?);
    let directory = tempfile::tempdir()?;
    std::fs::write(directory.path().join("world.wit"), WORLD)?;
    let options = perry_wit::CompileOptions {
        wit_dir: directory.path().into(),
        ..Default::default()
    };
    let from_files = perry_wit::compile_typescript(source, "example.ts", &options)?;
    assert_eq!(compiled.component, from_files.component);
    let artifacts = api::generate_sdk(&wit(WORLD), None)?;
    assert_eq!(
        artifacts
            .iter()
            .map(|artifact| artifact.name.as_str())
            .collect::<Vec<_>>(),
        ["world.d.ts", "imports.d.ts", "runtime.d.ts"]
    );
    assert!(String::from_utf8(artifacts[0].contents.clone())?.contains("run"));
    Ok(())
}

#[test]
fn the_sdk_and_compiler_qualify_only_colliding_interface_members() -> Result<()> {
    let contract = wit("package test:names;
         interface api { read: func() -> string; write: func(); }
         world task { export api; export api-read: func() -> bool; }");
    let sdk = api::generate_sdk(&contract, None)?;
    let declarations = std::str::from_utf8(&sdk[0].contents)?;
    let implementation = declarations
        .split_once("interface ComponentImplementation")
        .unwrap()
        .1;
    let names = implementation.lines().filter_map(|line| {
        let (name, _) = line.trim().split_once(": ")?;
        (!name.starts_with("readonly")).then_some(name)
    });
    assert_eq!(
        names.collect::<Vec<_>>(),
        ["apiRead", "testNamesApiRead", "apiWrite"]
    );
    let input = program(
        "export function testNamesApiRead() { return 'entry'; }
         export function apiWrite() {}
         export function apiRead() { return true; }",
    );
    api::compile(&input, &contract, &Options::default())?;
    Ok(())
}

#[test]
fn explicit_modules_and_packages_resolve_without_paths() -> Result<()> {
    let mut input = program(
        "import { double } from './math.js'; export function run(n: number) { return double(n); }",
    );
    input.modules.push(Module {
        name: "math.ts".into(),
        contents: b"export function double(n: number) { return n * 2; }".to_vec(),
    });
    let mut contract = wit(
        "package test:bytes; world example { use test:types/numbers.{number}; export run: func(n: number) -> number; }",
    );
    contract.dependencies.push(Package::Sources(vec![
        b"package test:types; interface numbers { type number = f64; }"
            .as_slice()
            .into(),
        b"package test:types; interface unused {}".as_slice().into(),
    ]));
    let compiled = api::compile(&input, &contract, &Options::default())?;
    let engine = wasmtime::Engine::default();
    let component =
        wasmtime::component::Component::new(&engine, compiled.component.unwrap().stripped)?;
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine).instantiate(&mut store, &component)?;
    let run = instance.get_typed_func::<(f64,), (f64,)>(&mut store, "run")?;
    assert_eq!(run.call(&mut store, (21.0,))?.0, 42.0);
    let missing = Wit {
        application: contract.application.clone(),
        dependencies: vec![],
    };
    let missing_err = api::compile(&input, &missing, &Options::default()).unwrap_err();
    assert_ne!(
        missing_err.primary().kind(),
        perry_wit_diagnostics::ErrorKind::Internal,
        "{missing_err:#}"
    );
    assert!(format!("{missing_err:#}").contains("test:types"));
    if let Package::Sources(sources) = &mut contract.application {
        sources.push(
            b"package test:bytes; interface additional {}"
                .as_slice()
                .into(),
        );
    }
    api::compile(&input, &contract, &Options::default())?;
    input.modules.clear();
    let unresolved = api::compile(&input, &contract, &Options::default()).unwrap_err();
    assert_ne!(
        unresolved.primary().kind(),
        perry_wit_diagnostics::ErrorKind::Internal,
        "{unresolved:#}"
    );
    assert!(format!("{unresolved:#}").contains("Cannot resolve"));
    Ok(())
}

#[test]
fn encoded_wit_and_invalid_bytes_are_reported() -> Result<()> {
    let (resolve, package) = perry_wit::component::wit::resolve_source("input.wit", WORLD)?;
    let encoded = wit_component::encode(&resolve, package, false)?;
    let contract = Wit {
        application: Package::Encoded(encoded),
        dependencies: vec![],
    };
    let input = program("export function run(n: number) { return n; }");
    api::compile(&input, &contract, &Options::default())?;
    for (input, contract, expected, code) in [
        (
            program("export function {"),
            wit(WORLD),
            "Parsing",
            perry_wit::codes::PARSE_ERROR,
        ),
        (
            Program {
                source: [255].as_slice().into(),
                modules: vec![],
            },
            wit(WORLD),
            "UTF-8",
            perry_wit::codes::INVALID_UTF8,
        ),
        (
            input.clone(),
            Wit {
                application: [255].as_slice().into(),
                dependencies: vec![],
            },
            "UTF-8",
            perry_wit::codes::INVALID_UTF8,
        ),
        (
            input,
            wit("invalid WIT"),
            "expected",
            perry_wit::codes::WIT_PARSE,
        ),
    ] {
        let error = api::compile(&input, &contract, &Options::default()).unwrap_err();
        assert_eq!(error.primary().code(), code, "{error:#}");
        assert!(format!("{error:#}").contains(expected), "{error:#}");
    }
    Ok(())
}

#[test]
fn content_api_resolves_only_supplied_files_and_packages() -> Result<()> {
    if std::env::var_os("PERRY_CONTENT_PROBE").is_some() {
        let input = program("export function run(n: number): number { return n; }");
        api::compile(&input, &wit(WORLD), &Options::default())?;
        api::generate_sdk(
            &wit("package test:http; world example { import wasi:http/client@0.3.0; }"),
            None,
        )?;
        let err = api::compile_core(&program("export { run } from './hidden';")).unwrap_err();
        assert_ne!(
            err.primary().kind(),
            perry_wit_diagnostics::ErrorKind::Internal,
            "{err:#}"
        );
        return Ok(());
    }
    let directory = tempfile::tempdir()?;
    std::fs::write(
        directory.path().join("hidden.ts"),
        "export function run(): number { return 42; }",
    )?;
    std::fs::write(
        directory.path().join("package.json"),
        r#"{"type":"commonjs"}"#,
    )?;
    let result = std::process::Command::new(std::env::current_exe()?)
        .args([
            "--exact",
            "content_api_test::content_api_resolves_only_supplied_files_and_packages",
        ])
        .env("PERRY_CONTENT_PROBE", "1")
        .env("WASI_WIT_PATH", "/unavailable-wasi")
        .current_dir(directory.path())
        .output()?;
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(())
}
