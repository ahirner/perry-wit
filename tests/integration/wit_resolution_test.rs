use crate::world::Compiler::Standard;
use perry_wit::api::{self, Package, Wit};
use std::{fs, path::PathBuf};

use perry_wit::component::wit::{resolve_source, resolve_wit};

#[test]
fn local_dependencies_are_combined_with_missing_ambient_wasi_packages() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().to_path_buf();
    fs::create_dir_all(root.join("deps")).unwrap();
    fs::write(
        root.join("world.wit"),
        "package test:resolution; world test { import wasi:http/client@0.3.0; }",
    )
    .unwrap();
    assert!(
        resolve_wit(&root).is_ok(),
        "an empty deps directory must still load ambient WASI"
    );

    fs::create_dir_all(root.join("deps/custom")).unwrap();
    fs::write(root.join("deps/custom/package.wit"), "package test:custom; interface api { use wasi:clocks/types@0.3.0.{duration}; wait: async func(delay: duration); }").unwrap();
    fs::write(root.join("world.wit"), "package test:resolution; world test { import test:custom/api; import wasi:http/client@0.3.0; }").unwrap();
    let ambient = std::env::var_os("WASI_WIT_PATH")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("wit/deps"));
    fs::create_dir_all(root.join("deps/clocks")).unwrap();
    for file in fs::read_dir(ambient.join("clocks")).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_some_and(|ext| ext == "wit") {
            fs::copy(
                &path,
                root.join("deps/clocks").join(path.file_name().unwrap()),
            )
            .unwrap();
        }
    }
    fs::write(
        root.join("deps/clocks/local.wit"),
        "package wasi:clocks@0.3.0; interface local-marker {}",
    )
    .unwrap();
    let (resolve, _) = resolve_wit(&root).unwrap();
    let clocks_package = resolve
        .packages
        .iter()
        .find(|(_, package)| package.name.namespace == "wasi" && package.name.name == "clocks")
        .unwrap()
        .1;
    assert!(
        clocks_package.interfaces.contains_key("local-marker"),
        "local packages must take precedence over ambient packages"
    );
    assert_eq!(
        resolve
            .packages
            .iter()
            .filter(|(_, package)| package.name.namespace == "wasi" && package.name.name == "clocks")
            .count(),
        1
    );
}

pub(super) fn source_and_encoded(source: &str) -> anyhow::Result<[Package; 2]> {
    let group = wit_parser::UnresolvedPackageGroup::parse("fixture.wit", source)
        .map_err(|(map, error)| anyhow::anyhow!(error.render(&map)))?;
    let mut resolve = wit_parser::Resolve::new();
    let package = resolve.push_groups(group, Vec::new())?;
    Ok([
        source.as_bytes().into(),
        Package::Encoded(wit_component::encode(&resolve, package, false)?),
    ])
}

#[test]
fn partial_supplied_packages_do_not_resolve_unrelated_standards() -> anyhow::Result<()> {
    let source = "package test:producer@1.0.0;
        interface api { use wasi:clocks/system-clock@0.3.0.{instant}; read: func() -> option<instant>; }
        world producer { export api; }
        package wasi:clocks@0.3.0 {
            interface system-clock { record instant { seconds: s64, nanoseconds: u32 } }
        }";
    for dependency in source_and_encoded(source)? {
        let generate = |interface| {
            api::generate_sdk(
                &Wit {
                    application: format!(
                        "package test:consumer; world consumer {{ import {interface}; }}"
                    )
                    .as_bytes()
                    .into(),
                    dependencies: vec![dependency.clone()],
                },
                Some("consumer"),
            )
        };
        generate("test:producer/api@1.0.0")?;
        let error = generate("wasi:clocks/types@0.3.0").unwrap_err();
        assert_ne!(
            error.primary().kind(),
            perry_wit_diagnostics::ErrorKind::Internal
        );
        assert_eq!(error.primary().code(), perry_wit::codes::WIT_DEPENDENCY);
        let message = format!("{error:#}");
        assert!(
            message.contains("types") && message.contains("wasi:clocks"),
            "{message}"
        );
    }
    Ok(())
}

#[test]
fn ambient_packages_keep_explicit_and_transitive_precedence() -> anyhow::Result<()> {
    if let Some(directory) = std::env::var_os("PERRY_AMBIENT_WIT_PROBE") {
        let (resolve, _) = resolve_wit(&PathBuf::from(directory).join("application"))?;
        let mut random_packages = resolve
            .packages
            .iter()
            .map(|(_, package)| package)
            .filter(|package| package.name.to_string() == "wasi:random@0.3.0");
        let random = random_packages.next().expect("ambient random package");
        assert!(random_packages.next().is_none(), "duplicate random package");
        assert!(
            random.interfaces.contains_key("ambient-marker"),
            "the encoded ambient package must take precedence over embedded sources"
        );
        for (explicit, expected) in [
            ("", wit_parser::Type::U32),
            (
                "package test:n@1.0.0 { interface api { type value = u64; } }",
                wit_parser::Type::U64,
            ),
        ] {
            for imports in [
                "import test:n/api@1.0.0; import test:b/api@1.0.0;",
                "import test:b/api@1.0.0; import test:n/api@1.0.0;",
                "import test:b/api@1.0.0;",
            ] {
                let source =
                    format!("package test:consumer; world consumer {{ {imports} }} {explicit}");
                let (resolve, _) = resolve_source("consumer.wit", &source)?;
                let package = resolve
                    .packages
                    .iter()
                    .find(|(_, package)| package.name.to_string() == "test:n@1.0.0")
                    .expect("selected transitive package")
                    .1;
                let api = &resolve.interfaces[package.interfaces["api"]];
                let value = &resolve.types[api.types["value"]].kind;
                assert!(
                    matches!(value, wit_parser::TypeDefKind::Type(found) if *found == expected),
                    "{imports} (explicit={explicit}): {value:?}"
                );
            }
        }
        return Ok(());
    }

    let directory = tempfile::tempdir()?;
    let ambient = directory.path().join("ambient");
    let application = directory.path().join("application");
    fs::create_dir(&ambient)?;
    fs::create_dir(&application)?;
    fs::write(
        application.join("world.wit"),
        "package test:encoded-ambient; world test {
            import wasi:random/random@0.3.0;
            import wasi:random/ambient-marker@0.3.0;
        }",
    )?;
    let mut sources = wit_parser::SourceMap::new();
    let standard = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("wit/deps/random");
    for entry in fs::read_dir(standard)? {
        let path = entry?.path();
        if path.extension().is_some_and(|extension| extension == "wit") {
            sources.push_str(&path.to_string_lossy(), fs::read_to_string(&path)?);
        }
    }
    sources.push_str(
        "ambient-marker.wit",
        "package wasi:random@0.3.0; interface ambient-marker {}",
    );
    let package = sources
        .parse()
        .map_err(|(map, error)| anyhow::anyhow!(error.render(&map)))?;
    let mut resolve = wit_parser::Resolve::new();
    let package = resolve.push_groups(package, Vec::new())?;
    fs::write(
        ambient.join("random.wasm"),
        wit_component::encode(&resolve, package, false)?,
    )?;

    fs::write(
        ambient.join("a.wit"),
        "package test:n@1.0.0; interface api { type value = u32; }",
    )?;
    fs::write(
        ambient.join("b.wit"),
        "package test:b@1.0.0;
        interface api { use test:n/api@1.0.0.{value}; read: func() -> value; }
        package test:n@1.0.0 { interface api { type value = string; } }
        package test:unrelated@1.0.0 { interface api { use missing:dependency/api.{value}; read: func() -> value; } }",
    )?;

    let result = std::process::Command::new(std::env::current_exe()?)
        .args([
            "--exact",
            "wit_resolution_test::ambient_packages_keep_explicit_and_transitive_precedence",
            "--nocapture",
        ])
        .env("PERRY_AMBIENT_WIT_PROBE", directory.path())
        .env("WASI_WIT_PATH", ambient)
        .output()?;
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && stdout.contains("1 passed"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(())
}

/// Local source types win over SDK name matches, and same-named records of different WIT
/// interfaces resolve in their own modules.
#[test]
fn source_and_interface_types_resolve_in_their_own_modules() -> anyhow::Result<()> {
    let directory = tempfile::tempdir()?;
    fs::write(
        directory.path().join("domain.ts"),
        "export interface Options { label: string }",
    )?;
    let main = directory
        .path()
        .join("main.ts")
        .to_string_lossy()
        .into_owned();
    let source = "import type { Options } from './domain.ts';
        const Options = 1;
        export function run(x: number): number {
            const item: Options = { label: 'hi' };
            return Options + item.label.length + x;
        }";
    let mut guest =
        crate::core_program::Program::from_wasm(perry_wit::compile_core(source, &main)?);
    assert_eq!(guest.number("run", 4.0), 7.0);
    for (wit, path, source) in [
        (
            "package test:local; world run {record options {count:u32} export run:func(value:options)->u32;}",
            main.as_str(),
            "import type { Options } from './domain.ts'; import type { Options as WitOptions } from './types/world'; function size(value:Options){return value.label.length;} export function run(value:WitOptions){return size({label:'abc'}) + value.count;}",
        ),
        (
            "package test:host; interface api { label: func(value:string)->u32; } world run { import api; export run: func()->u32; }",
            main.as_str(),
            "import { type Options } from './domain.ts';
             import { label as Options } from 'test:host/api';
             export function run():number {const row:Options={label:'hi'};return Options(row.label);}",
        ),
        (
            "package test:scoped; interface left {record options {count:u32}} interface right {record options {label:string}} world run {use left.{options as left-options}; use right.{options as right-options}; export run:func(left:left-options,right:right-options)->u32;}",
            "scoped.ts",
            "import type { Options as Left } from 'test:scoped/left'; import type { Options as Right } from 'test:scoped/right'; export function run(left:Left,right:Right) {return left.count + right.label.length;}",
        ),
    ] {
        Standard.compile(wit, "run", path, source)?;
    }

    // WIT types re-exported by a local module resolve even when the module is only type-imported
    // and never evaluated, whether or not the world itself mentions the type.
    fs::write(
        directory.path().join("docs.ts"),
        "throw new Error('type-only module must not evaluate');\n\
         import type { Doc } from 'repro:reexport/types';\n\
         const Doc = 1;\n\
         export type { Doc };",
    )?;
    fs::write(
        directory.path().join("direct.ts"),
        "export type { Doc as DirectDoc } from 'repro:reexport/types';\n\
         export type { u64 as Wide } from 'perry:types';",
    )?;
    fs::write(
        directory.path().join("sdk_reexport.ts"),
        "import type { Doc, WitInput } from './types/world';\n\
         export type { Doc, WitInput };",
    )?;
    fs::write(
        directory.path().join("shadow_reexport.ts"),
        "interface Doc { count: number }\n\
         export function localCount(d: Doc): number { return d.count; }\n\
         export type { Doc, WitInput as InputBytes } from './types/world';",
    )?;
    fs::write(
        directory.path().join("bad_foreign.ts"),
        "export type { Doc } from 'unrelated:thing/unknown';",
    )?;
    fs::write(
        directory.path().join("bad_missing.ts"),
        "export type { Doc } from './missing';",
    )?;
    let reexport_entry = directory
        .path()
        .join("repro.ts")
        .to_string_lossy()
        .into_owned();
    let unused_world = "package repro:reexport;\n\
                        interface types { record doc { text: string } }\n\
                        world repro { export run: func() -> u32; }";
    let used_world = "package repro:reexport;\n\
                      interface types { record doc { text: string } }\n\
                      world repro { use types.{doc}; export run: func(doc: doc) -> u32; }";
    let bytes_world = "package repro:reexport;\n\
                       interface types { record doc { text: string } }\n\
                       world repro { use types.{doc}; export run: func(doc: doc) -> list<u8>; }";
    let sdk = directory.path().join("types");
    fs::create_dir_all(&sdk)?;
    let full = format!("{used_world}
        interface other {{ record date {{ day: string }} }}
        world full {{ use types.{{doc}}; use other.{{date}}; export all: func(d: doc, value: date); }}");
    for file in api::generate_sdk(
        &Wit {
            application: full.as_bytes().into(),
            dependencies: vec![],
        },
        Some("full"),
    )? {
        fs::write(sdk.join(file.name), file.contents)?;
    }
    fs::write(
        directory.path().join("bad_sdk.ts"),
        "export type { DocInput as Doc } from './types/world';",
    )?;
    fs::write(
        directory.path().join("inline.ts"),
        "export type { Doc } from 'api';",
    )?;
    fs::write(
        directory.path().join("inline_via.ts"),
        "import type { Doc } from 'api'; export type { Doc };",
    )?;
    for (wit, source) in [
        (
            full.as_str(),
            "import type { Doc, Date as OtherDate } from './types/world.js';
             function day(value: OtherDate): string { return value.day; }
             export function run(doc: Doc): number { return doc.text.length; }",
        ),
        (
            "package repro:reexport; world repro { import api: interface { record doc { text: string } } export run: func() -> u32; }",
            "import type { Doc } from './inline'; import type { Doc as Other } from './inline_via'; function read(doc:Doc, other:Other) {return doc.text.length + other.text.length;} export function run(){return read({text:'a'}, {text:'b'});}",
        ),
        (
            unused_world,
            "import type { Doc } from './docs.ts';\n\
             function count(docs: Doc[]): number { return docs.length; }\n\
             export function run(): number { return count([]); }",
        ),
        (
            used_world,
            "import type { Doc } from './docs.ts';\n\
             export function run(doc: Doc): number { return doc.text.length; }",
        ),
        (
            used_world,
            "import type { DirectDoc, Wide } from './direct.ts';\n\
             function size(value: Wide): number { return Number(value); }\n\
             export function run(doc: DirectDoc): number { return doc.text.length + size(0n); }",
        ),
        (
            bytes_world,
            "import type { Doc, WitInput } from './sdk_reexport.ts';\n\
             function pass(value: WitInput<Uint8Array>): WitInput<Uint8Array> { return value; }\n\
             export function run(doc: Doc): WitInput<Uint8Array> { return pass(doc.text); }",
        ),
        (
            bytes_world,
            "import { localCount } from './shadow_reexport.ts';\n\
             import type { Doc, InputBytes } from './shadow_reexport.ts';\n\
             function pass(value: InputBytes<Uint8Array>): InputBytes<Uint8Array> { return value; }\n\
             export function run(doc: Doc): InputBytes<Uint8Array> { return localCount({ count: 1 }) > 0 ? pass(doc.text) : pass('fallback'); }",
        ),
    ] {
        Standard.compile(wit, "repro", &reexport_entry, source)?;
    }
    for (source, expected) in [
        (
            "import type {Doc} from './bad_sdk'; export function run(doc:Doc) {return doc.text.length;}",
            "undeclared SDK input alias",
        ),
        (
            "export function run(doc:DocInput):number {return doc.text.length;}",
            "undeclared bare SDK input alias",
        ),
        (
            "export function run(doc:ReproReexportTypesDocInput):number {return doc.text.length;}",
            "undeclared qualified SDK input alias",
        ),
        (
            "export {} from './missing/world.js'; export function run(doc:Doc) {return doc.text.length;}",
            "an empty re-export requires a runtime module",
        ),
        (
            "import type { Doc } from './bad_foreign.ts';\n\
             export function run(doc: Doc): number { return doc.text.length; }",
            "unrelated foreign module must not supply world types",
        ),
        (
            "import type { Doc } from './bad_missing.ts';\n\
             export function run(doc: Doc): number { return doc.text.length; }",
            "missing local module must not become an SDK import",
        ),
    ] {
        assert!(
            Standard
                .compile(used_world, "repro", &reexport_entry, source)
                .is_err(),
            "{expected}"
        );
    }

    // Imported WIT types whose name collides with a JS built-in (`Error`) stay bound to the WIT
    // type without shadowing built-in `Error` values in the same module.
    let error_wit = "package repro:case@0.1.0;\n\
                     interface types { variant error { conflict(string), unavailable(string) } }\n\
                     world repro {\n\
                       use types.{error};\n\
                       export apply: func(fail: bool) -> result<_, error>;\n\
                     }";
    Standard.compile(
        error_wit,
        "repro",
        "wit-error-name.ts",
        "import type { Error } from 'repro:case/types@0.1.0';\n\
         export function apply(fail: boolean): { ok: true } | { ok: false; error: Error } {\n\
           if (fail) return { ok: false, error: { tag: 'conflict', val: 'taken' } };\n\
           const check = new Error('builtin');\n\
           if (check.message.length === 0) return { ok: false, error: { tag: 'unavailable', val: 'empty' } };\n\
           return { ok: true };\n\
         }",
    )?;
    let variants = "package repro:case@0.1.0;
        interface types {
            record pause { note: option<string> }
            variant entry { item(string), skip(pause) }
            record row { label: string, note: option<string>, state: entry }
        }
        world repro { use types.{entry}; export run: func(names: list<string>) -> list<entry>; }";
    fs::write(
        directory.path().join("entry.ts"),
        "import type { Entry } from 'repro:case/types@0.1.0';
         export function itemEntry(name: string): Entry { return { tag: 'item', val: name }; }",
    )?;
    Standard.compile(
        variants,
        "repro",
        &reexport_entry,
        "import type { Entry, Row } from 'repro:case/types@0.1.0';
         export function run(names: string[]): Entry[] {
             const entries: Entry[] = [];
             entries.push({ tag: 'skip', val: { note: null } });
             const state: Entry = { tag: 'item', val: names.join(',') };
             const rows: Row[] = [];
             rows.push({ label: 'a', note: null, state });
             entries.push(rows[0].state);
             return entries;
         }",
    )?;
    for callback in ["itemEntry", "name => itemEntry(name)"] {
        Standard.compile(
            variants,
            "repro",
            &reexport_entry,
            &format!(
                "import type {{ Entry as E }} from 'repro:case/types@0.1.0';
             import {{ itemEntry }} from './entry.ts';
             export function run(names: string[]): E[] {{ return names.map({callback}); }}"
            ),
        )?;
    }
    Ok(())
}

#[test]
fn wit_declarations_keep_their_identity_across_generic_and_async_joins() -> anyhow::Result<()> {
    let wit = "package test:batch;
        interface types {
            record row { label: string }
            record batch { items: list<row>, day: option<string> }
        }
        interface vendor { use types.{batch}; load: async func() -> batch; }
        world keys { use types.{batch}; export run: func(b: batch) -> bool; }
        world repro { import vendor; export run: async func() -> string; }";
    Standard.compile(
        wit,
        "keys",
        "keys.ts",
        "import type { Row, Batch } from 'test:batch/types';
         function index<T extends { label: string }>(rows: readonly T[]): Map<string, T> {
             return new Map(rows.map(row => [row.label, row] as const));
         }
         function has(keys: Set<string>) { return keys.has('a'); }
         export function run(b: Batch) {
             const first = index(b.items);
             const next = b.items.length ? index<Row>([{label: 'z'}]) : first;
             return has(new Set([...first.keys(), ...next.keys()]));
         }",
    )?;
    Standard.compile(
        wit,
        "repro",
        "join.ts",
        "import { load } from 'test:batch/vendor';
         import type { Batch } from 'test:batch/types';
         async function local(): Promise<Batch> { return { items: [{label: 'a'}], day: null }; }
         function merge(batches: Batch[]) { return batches.map(b => b.items[0].label).join(','); }
         export async function run(): Promise<string> {
             try { return merge(await Promise.all([local(), load()])); }
             catch { return 'error'; }
         }",
    )?;
    Ok(())
}
