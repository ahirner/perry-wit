//! Scalar export boundaries: which runtime pieces (memory, realloc, roots) are retained.
use super::{compile, inspect_wasm};
use crate::core_program::Program;
use crate::world::Compiler::Standard;
use anyhow::{Context, Result};
use wasmtime::Val;

#[test]
fn independent_scalar_boundaries_have_no_runtime_roots() -> Result<()> {
    let engine = wasmtime::Engine::default();
    for source in [
        "export function run(a:number,b:number) { return a+b; }",
        "export function run(a:number,b:number) { return [a,b].length+a; }",
        "export function run(a:number,b:number) { let sum=b; for(let i=0;i<a;i++)sum+=1; return sum; }",
        "export function run(a:number,b:number) { return a+b; } export function unused() { return String(Math.random()); }",
    ] {
        let compiled = compile(source, "func(a:f64,b:f64)->f64")?;
        let wasm = inspect_wasm(&compiled.core)?;
        assert_eq!(wasm.functions, 1, "export the implementation directly");
        assert_eq!(wasm.memories, 0);
        assert_eq!(wasm.imports, 0);
        assert_eq!(wasm.exports, ["run"]);
        assert!(compiled.core.len() < 2963);
        let (mut store, instance) =
            crate::world::instantiate(&engine, &compiled.component.unwrap().stripped)?;
        let run = instance.get_typed_func::<(f64, f64), (f64,)>(&mut store, "run")?;
        assert_eq!(run.call(&mut store, (5.0, 2.0))?, (7.0,));
    }
    Ok(())
}

#[test]
fn scalar_signatures_do_not_hide_runtime_effects() -> Result<()> {
    let engine = wasmtime::Engine::default();
    for source in [
        "export function run(a:number) { return String(a).length; }",
        "function check(a:number) { if(a<0)throw new Error('negative'); return a; } export function run(a:number) { try { return check(a); } catch { return -1; } }",
    ] {
        let compiled = compile(source, "func(a:f64)->f64")?;
        let wasm = inspect_wasm(&compiled.core)?;
        assert!(
            !wasm.has_start,
            "constant helper initialization must be resolved before instantiation"
        );
        assert!(
            !crate::world::function_names(&compiled.core)?.contains(&"__wasm_apply_data_relocs")
        );
        assert!(wasm.exports.contains(&"memory"), "{source}");
        assert!(wasm.exports.contains(&"cabi_post_run"), "{source}");
        assert!(!wasm.exports.contains(&"cabi_realloc"), "{source}");
        let (mut store, instance) =
            crate::world::instantiate(&engine, &compiled.component.unwrap().stripped)?;
        let run = instance.get_typed_func::<(f64,), (f64,)>(&mut store, "run")?;
        assert_eq!(run.call(&mut store, (1.0,))?, (1.0,));
    }
    for (registers, cleans_up) in [(true, true), (false, false)] {
        let source = format!(
            "const registry = new FinalizationRegistry<number>(() => {{}}); function track(a:number, on:boolean) {{ if(on)registry.register({{ a }}, a); return a; }} export function run(a:number) {{ return track(a, {registers}); }}"
        );
        let compiled = compile(&source, "func(a:f64)->f64")?;
        let names = crate::world::function_names(&compiled.core)?;
        assert_eq!(
            names.iter().any(|name| name.ends_with("runFinalizers")),
            cleans_up
        );
    }
    Ok(())
}

#[test]
fn fixed_globals_survive_post_return_and_alias_replacement_keeps_collection() -> Result<()> {
    let counter = compile(
        "let count=0; export function run(a:number) { try { count+=a; return count; } catch { return -1; } }",
        "func(a:f64)->f64",
    )?;
    let mut report = counter.allocation_report.lines();
    assert!(report.any(|line| line == "Linked helper functions: 0"));
    let wasm = inspect_wasm(&counter.core)?;
    assert!(!wasm.exports.contains(&"cabi_post_run"));
    let mut program = Program::from_wasm(counter.core);
    for n in 1..=128 {
        assert_eq!(program.number("run", 1.), n as f64);
    }

    let state = compile(
        r#"const state = {child: {n: 1}};
           const alias = state;
           export function run(a: number) {
               alias.child = {n: state.child.n + a};
               return state.child.n;
           }"#,
        "func(a:f64)->f64",
    )?;
    let report = &state.allocation_report;
    assert!(report.contains("instance (precise collection)"));
    let engine = wasmtime::Engine::default();
    let (mut store, instance) =
        crate::world::instantiate(&engine, &state.component.unwrap().stripped)?;
    let run = instance.get_typed_func::<(f64,), (f64,)>(&mut store, "run")?;
    for n in 2..=128 {
        assert_eq!(run.call(&mut store, (1.,))?, (n as f64,));
    }
    Ok(())
}

#[test]
fn fixed_byte_view_keeps_its_address_and_observes_every_step() -> Result<()> {
    let buffer = Standard.compile(
        "package test:buffer; world buffer { export view: func() -> list<u8>; export step: func(); }",
        "buffer",
        "buffer.ts",
        r#"const data = new Uint8Array(65536);
           export function view(): Uint8Array { return data; }
           export function step(): void {
               for (let i=0; i<data.length; i++) data[i] = (data[i]+i) & 255;
           }"#,
    )?;
    assert!(buffer.allocation_report.contains("fixed instance state"));
    let program = Program::from_wasm(buffer.core);
    let (guest, mut store) = (program.instance, program.store);
    let memory = guest
        .get_memory(&mut store, "memory")
        .context("missing memory")?;
    let view = guest.get_typed_func::<(), u32>(&mut store, "view")?;
    let step = guest.get_typed_func::<(), ()>(&mut store, "step")?;
    let post_view = guest.get_typed_func::<u32, ()>(&mut store, "cabi_post_view")?;
    let post_step = guest.get_typed_func::<(), ()>(&mut store, "cabi_post_step")?;
    let mut first = None;
    for n in 0..=32u8 {
        if n != 0 {
            step.call(&mut store, ())?;
            post_step.call(&mut store, ())?;
        }
        let result = view.call(&mut store, ())?;
        let mut bytes = [0; 8];
        memory.read(&store, result as usize, &mut bytes)?;
        let ptr = u32::from_le_bytes(bytes[..4].try_into()?) as usize;
        assert_eq!(u32::from_le_bytes(bytes[4..].try_into()?), 65536);
        post_view.call(&mut store, result)?;
        let region = (ptr, memory.data_size(&store));
        assert_eq!(*first.get_or_insert(region), region);
        let data = &memory.data(&store)[ptr..ptr + 65536];
        for (i, &byte) in data.iter().enumerate() {
            assert_eq!(byte, n.wrapping_mul(i as u8), "step {n}, byte {i}");
        }
    }
    Ok(())
}

#[test]
fn unused_host_imports_do_not_root_the_allocator() -> Result<()> {
    let compiled = Standard.compile(
        "package test:unused; world test { import label: func() -> string; export run: func(a:f64)->f64; }",
        "test",
        "unused.ts",
        "export function run(a:number) { return String(a).length; }",
    )?;
    assert!(
        !inspect_wasm(&compiled.core)?
            .exports
            .contains(&"cabi_realloc")
    );
    // Component encoding validates the reachable import and export ABI without realloc.
    assert!(compiled.component.is_some());
    Ok(())
}

#[test]
fn fetching_a_url_keeps_only_the_href_path() -> Result<()> {
    let wit = "package test:client;
        world client {
            import wasi:http/types@0.3.0;
            import wasi:http/client@0.3.0;
            export status: async func(input: string) -> result<u32, string>;
        }";
    let source = "export async function status(input: string): Promise<number> {
        const url = new URL(input);
        return (await fetch(url)).status;
    }";
    let compiled = Standard.compile(wit, "client", "fetch.ts", source)?;
    let href = Standard.component(
        wit,
        "client",
        "fetch.ts",
        &source.replace("fetch(url)", "fetch(url.href)"),
    )?;
    assert!(compiled.component.unwrap().stripped == href);
    let names = crate::world::function_names(&compiled.core)?;
    for helper in [
        "fetchRequest",
        "primitive",
        "joinElements",
        "std_json_to_number",
        "std_json_to_object",
        "std_json_display",
    ] {
        assert!(!names.contains(&helper), "{helper}");
    }
    Ok(())
}

#[test]
fn unreachable_functions_do_not_add_code_or_host_requirements() -> Result<()> {
    let source = r#"
function recur(n: number): number { if (n <= 0) return 2; return recur(n - 1) + 1; }
async function next(n: number) { return recur(n); }
export async function run(n: number) { return await next(n); }
"#;
    let extra = r#"
function unusedCycle(n: number) { return unusedOther(n); }
function unusedOther(n: number): number { return unusedCycle(n); }
async function unusedFetch(): Promise<string> { return await (await fetch('https://example.test')).text(); }
function unusedLog() { console.log('unreachable'); }
"#;
    let build = |source: &str| perry_wit::compile_core(source, "case.ts").expect("source compiles");
    let core = build(source);
    assert_eq!(core, build(&format!("{source}{extra}")));
    let mut program = Program::from_wasm(core);
    assert_eq!(program.number("run", 5.0), 7.0);

    let borrowed = r#"
const abs = Math.abs;
const table: any = JSON.parse('{"a": -1}');
export function run(key: string) { return typeof missing + String(abs(table[key])); }
"#;
    let signature = "func(key: string) -> string";
    compile(borrowed, signature)?;
    let frozen = r#"
const abs = Math.abs;
export function run(n: number): number {
  return Object.isFrozen(abs) && !Reflect.deleteProperty(abs, "name") ? Number(abs(n)) : -1;
}
"#;
    assert_eq!(Program::new(frozen).number("run", -7.0), 7.0);
    let unknown = r#"
const { btoa: encode } = globalThis;
export function run(key: string) {
  const root = globalThis;
  if (typeof root[key] !== "function") return "absent";
  if (key === "fetch") {
    try { root[key]("https://example.test/"); return "unexpected request"; }
    catch (e) { if (!(e instanceof TypeError)) return "unexpected error"; }
  }
  const { URL: Link, DataView: View } = root;
  const view = new View(new ArrayBuffer(16), 2, 8);
  view.setUint32(0, 42);
  if (view.constructor !== View || view.getUint32(0) !== 42) return "bad view";
  const url = new Link("path", "https://example.test/").toString();
  return root.atob(encode(key)) + "|" + url;
}"#;
    let component = compile(unknown, signature)?.component.unwrap();
    let engine = wasmtime::Engine::default();
    let (mut store, instance) = crate::world::instantiate(&engine, &component.stripped)?;
    let run = instance.get_typed_func::<(String,), (String,)>(&mut store, "run")?;
    for name in ["fetch", "URL", "btoa"] {
        assert_eq!(
            run.call(&mut store, (name.to_owned(),))?.0,
            format!("{name}|https://example.test/path")
        );
    }
    let math = r#"
export function run(key: string) {
  try { return String(Math[key](1)); }
  catch (e) { return e instanceof TypeError ? "missing" : "unexpected"; }
}"#;
    let component = compile(math, signature)?.component.unwrap();
    let (mut store, instance) = crate::world::instantiate(&engine, &component.stripped)?;
    let run = instance.get_typed_func::<(String,), (String,)>(&mut store, "run")?;
    for (name, expected) in [("abs", "1"), ("random", "missing")] {
        assert_eq!(run.call(&mut store, (name.to_owned(),))?.0, expected);
    }
    let Err(error) = compile(
        "export function run() { return Math.random(); }",
        "func()->f64",
    ) else {
        anyhow::bail!("a direct call to Math.random requires an import");
    };
    assert!(error.to_string().contains("wasi:random"), "{error}");
    Ok(())
}

/// A parameter of a type without `null` or `undefined` is neither, so the branch of such a test
/// adds nothing. A `switch` case of `undefined` and strict equality of distinct primitive kinds
/// test absence, so no value is boxed.
#[test]
fn absence_tests_add_no_branches_or_boxing() -> Result<()> {
    let source = |test: &str| {
        format!(
            r#"
function unit<P>(options: P) {{ {test}const {{ unit }} = options; return unit; }}
function code(u: string | undefined): number {{
  switch (u) {{ case undefined: return 0; case "a": return 1; }}
  return 2;
}}
export function run(n: number) {{
  const units: (string | undefined)[] = ["a", undefined, "b"];
  const counts: (number | undefined)[] = [n, undefined];
  return code(unit({{ unit: n > 0 ? "a" : "b" }})) * 100 + code(units[n % 3]) * 10 + (units[1] === counts[1] ? 1 : 0);
}}
"#
        )
    };
    let core = perry_wit::compile_core(&source(""), "case.ts")?;
    let tested = source("if (options === undefined) { return options; } ");
    assert_eq!(core, perry_wit::compile_core(&tested, "case.ts")?);
    assert!(!core.windows(12).any(|name| name == b"std_json_box"));
    let mut program = Program::from_wasm(core);
    assert_eq!(program.number("run", 2.0), 121.0);
    assert_eq!(program.number("run", 1.0), 101.0);
    Ok(())
}

#[test]
fn named_global_receivers_keep_the_constructor_and_calls_can_expose_this() -> Result<()> {
    let named = r#"
export function run(x: number) {
    let root: any;
    const View = (root = globalThis).Uint16Array;
    const a = new View([x]);
    return root.Uint16Array === View ? Number(a[0]) : -1;
}
"#;
    let core = perry_wit::compile_core(named, "named-global.ts")?;
    let names = crate::world::function_names(&core)?;
    assert!(!names.contains(&"std_bigint_parse"));
    assert_eq!(Program::from_wasm(core).number("run", -5.0), 65531.0);

    let called = r#"
export function run(x: number) {
    const root: any = globalThis;
    root.pick = function (this: any, key: string) { return this[key]; };
    const View = root.pick("Int8Array");
    return Number(new View([x])[0]);
}
"#;
    let component = compile(called, "func(x: f64) -> f64")?.component.unwrap();
    let engine = wasmtime::Engine::default();
    let (mut store, instance) = crate::world::instantiate(&engine, &component.stripped)?;
    let run = instance.get_typed_func::<(f64,), (f64,)>(&mut store, "run")?;
    assert_eq!(run.call(&mut store, (250.0,))?, (-6.0,));
    Ok(())
}

#[test]
fn dynamic_array_writes_only_coerce_objects_when_a_view_can_receive_them() -> Result<()> {
    for (setup, read, coerces) in [
        ("const a: any = JSON.parse('[0]');", "a[0].value", false),
        (
            "class View extends Int16Array {} const a = new View(1);",
            "a[0]",
            true,
        ),
    ] {
        let source = format!(
            r#"
export function run(x: number) {{
    {setup}
    a[0] = {{ value: x, valueOf() {{ return x + 1; }} }};
    return Number({read});
}}
"#
        );
        let core = perry_wit::compile_core(&source, "indexed-object.ts")?;
        let names = crate::world::function_names(&core)?;
        assert_eq!(
            names.contains(&"std_json_is_element_key"),
            coerces,
            "{setup}"
        );
        assert_eq!(
            Program::from_wasm(core).number("run", 5.0),
            if coerces { 6.0 } else { 5.0 }
        );
    }
    Ok(())
}

#[test]
fn declared_storage_keeps_native_operands() -> Result<()> {
    let table = "interface Table { rows?: Map<string, number>; names?: Record<string, number> }";
    let list = "interface List { rows: ([string, number] | null)[] }
        function pass(list: List): List { return { rows: list.rows }; }";
    for (declarations, body, expected) in [
        (
            "",
            "const ints = new Int32Array([n, -257]);
             const mapped = Array.from(ints, (value, index) => value + index);
             ints.set([9], 1);
             return mapped[0] + mapped[1] + ints[1] + ints.byteOffset + ints.byteLength
                 + ints.buffer.byteLength;",
            -228.0,
        ),
        (
            table,
            "const table: Table = {}; table.rows = new Map(); table.rows.set('a', n);
             return (table.rows.get('a') ?? 0) + 1;",
            4.0,
        ),
        (
            table,
            "const table: Table = { rows: new Map() }; table.names = {}; table.names['a'] = n;
             return table.names['a'] + 1;",
            4.0,
        ),
        (
            "class Table { rows?: Map<string, number> }",
            "const table = new Table(); table.rows = new Map(); table.rows.set('a', n);
             return (table.rows.get('a') ?? 0) + 1;",
            4.0,
        ),
        (
            "",
            "const values = JSON.parse('[1, 2]') as number[]; let sum = n;
             for (const value of values) sum += value; return sum;",
            6.0,
        ),
        (
            list,
            "const rows: ([string, number] | null)[] = JSON.parse(n > 0 ? '[[\"a\", 1], null]' : '[null]');
             const row = pass({ rows }).rows[0]; return row ? row[1] + n : 0;",
            4.0,
        ),
        (
            "type Body = string | Uint8Array; interface Message { body: Body }",
            "const messages: Message[] = [{ body: new Uint8Array([n]) }, { body: 'ab' }];
             messages[1].body = messages[0].body; messages[0].body = 'text'; let sum = 0;
             for (const { body } of messages) sum += typeof body === 'string' ? body.length : body[0];
             return sum;",
            7.0,
        ),
    ] {
        let source = format!("{declarations} export function run(n: number): number {{ {body} }}");
        let core = perry_wit::compile_core(&source, "case.ts")?;
        let names = crate::world::function_names(&core)?;
        let dynamic = names.iter().find(|name| name.starts_with("std_json_"));
        assert_eq!(dynamic, None, "{body}");
        assert_eq!(
            Program::from_wasm(core).number("run", 3.0),
            expected,
            "{body}"
        );
    }
    Ok(())
}

#[test]
fn replaced_iterator_belongs_to_one_typed_array() -> Result<()> {
    let source = r#"
export function run(n: number) {
    const changed = new Int32Array([n]);
    const untouched = new Int32Array([n]);
    const alias = changed;
    Object.assign(alias, { [Symbol.iterator]() { return [3].values(); } });
    let total = 0;
    for (const value of changed) total += Number(value);
    for (const value of untouched) total += Number(value);
    return total + Number([...changed][0]) + Number(Array.from(untouched, value => value * 2)[0]);
}
"#;
    let core = perry_wit::compile_core(source, "case.ts")?;
    assert_eq!(Program::from_wasm(core).number("run", 5.0), 21.0);
    Ok(())
}

#[test]
fn linked_function_names_identify_executing_frames() {
    let mut program = Program::new(
        "export function spin(n: number) { let text = ''; while (n > 0) { text += String(n); n--; } return text; }",
    );
    program.store.set_fuel(50_000).unwrap();
    let function = program
        .instance
        .get_func(&mut program.store, "spin")
        .unwrap();
    let error = function
        .call(
            &mut program.store,
            &[Val::F64(1_000.0_f64.to_bits())],
            &mut [Val::I32(0)],
        )
        .unwrap_err();
    let trace = error
        .downcast_ref::<wasmtime::WasmBacktrace>()
        .expect("fuel trap has guest frames");
    assert!(
        trace
            .frames()
            .iter()
            .any(|frame| frame.func_name() == Some("spin")),
        "{error:#}"
    );
}

#[test]
fn repeated_leaf_calls_keep_a_bounded_compilation_size() {
    let calls = (0..80)
        .map(|i| format!("sum += choose(n, {i});"))
        .collect::<String>();
    let source = format!(
        r#"
function choose(a: number, b: number) {{
  if (a < b) return a + b;
  if (a > b) return a - b;
  return a * b;
}}
export function run(n: number) {{ let sum = 0; {calls} return sum; }}
"#
    );
    let mut program = Program::new(&source);
    let expected = (0..80)
        .map(|i| {
            let b = i as f64;
            if 7.0 < b {
                7.0 + b
            } else if 7.0 > b {
                7.0 - b
            } else {
                7.0 * b
            }
        })
        .sum::<f64>();
    assert_eq!(program.number("run", 7.0), expected);
    assert!(
        program.wasm.len() < 15_000,
        "bounded inlining grew the component unexpectedly"
    );
}

/// Only calls that can still throw after specialization need a status result.
#[test]
fn proven_non_throwing_exports_have_no_status_result() -> Result<()> {
    let mut program = Program::from_wasm(perry_wit::compile_core(
        r#"
interface Item { n:number }
interface Pair<Item,Other=Item> { a:Item; b:Other }
interface Page<T> {items:T[];next:string|null}
interface Base<T> {value:T}
interface Entry<T=string> extends Base<T> {}
type Box<T> = {item:T};
interface Link<T> {value:T;next:Link<T>|null}
function size(page:Page<Entry>) {const items = page.items; const first = items[0]; return first.value.length;}
function unbox(box:Box<number>) {return box.item;}
export function run():number {
 const value:Pair<string,Item> = {a:'x',b:{n:17}};
 const defaults:Pair<string> = {a:'a',b:'bc'};
 const page:Page<Entry> = {items:[{value:'hello'}],next:null};
 const explicit:Pair<string,string> = defaults;
 const link:Link<number> = {value:3,next:null};
 return value.b.n + explicit.b.length + size(page) + unbox({item:2}) + link.value;
}

export function charLoop(s: string) {
 let count = 0;
 for (let i = 0; i < s.length; i++) { if (s[i] === '-') count++; }
 return count;
}

export function typedText(s: string, n: number) {
 return s.padStart(8, '*') + s.charAt(n) + s.slice(1, n) + s.trim().toUpperCase() + s.concat(s, 'x') + s.indexOf('-', n);
}

export function repeated(s: string, n: number) { return s.repeat(n); }
export function padded(s: string, n: number) { return s.padStart(n, '*'); }

export function dated(ms: number) {
 const date = new Date(ms);
 date.setUTCHours(1, 2);
 return date.getUTCFullYear() + date.getUTCHours() + date.getTime();
}
"#,
        "projections.ts",
    )?);
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 29.0);
    for (export, results) in [
        ("run", 1),
        ("charLoop", 1),
        ("typedText", 1),
        ("repeated", 2),
        ("padded", 2),
        ("dated", 1),
    ] {
        let function = program
            .instance
            .get_func(&mut program.store, export)
            .with_context(|| format!("missing export {export}"))?;
        assert_eq!(
            function.ty(&program.store).results().len(),
            results,
            "{export}"
        );
    }
    Ok(())
}

#[test]
fn guarded_index_preserves_wrapping_at_loop_exit() -> Result<()> {
    use wasmparser::Operator::{I32Add, I32Load8U, I32TruncSatF64S};

    let source = r#"
export function run(n: number) {
    const bytes = new Uint8Array(n);
    let sum = 0;
    let i = 0;
    for (; i < bytes.length; i += 4294967297) sum += bytes[i];
    return sum + Math.clz32(i);
}"#;
    let core = perry_wit::compile_core(source, "guarded.ts")?;
    assert!(inspect_wasm(&core)?.bodies.iter().any(|body| {
        body.windows(3)
            .any(|ops| matches!(ops, [I32TruncSatF64S, I32Add, I32Load8U { .. }]))
    }));
    let mut program = Program::from_wasm(core);
    assert_eq!(program.number("run", 0.0), 32.0);
    assert_eq!(program.number("run", 1.0), 31.0);
    Ok(())
}

#[test]
fn byte_extents_preserve_subview_and_index_semantics() -> Result<()> {
    for (view, bounds, step, index, expected, checked) in [
        ("bytes", 0..8, 1, "i", 36.0, false),
        ("bytes", -1..2, 1, "i + 1", 6.0, false),
        ("bytes", -1..3, 2, "i + 1", 4.0, false),
        ("bytes.subarray(2, 6)", 0..4, 1, "i", 18.0, false),
        ("bytes.subarray(-6, -2)", 0..4, 1, "i", 18.0, false),
        (
            "bytes.subarray(1, 7).subarray(1, 5)",
            0..4,
            1,
            "i",
            18.0,
            false,
        ),
        ("bytes.subarray(4, 4)", 0..1, 1, "i", 1000.0, true),
        ("bytes", 0..4, 1, "i * 2", 16.0, false),
        ("bytes", 0..5, 1, "i * 2", 1016.0, true),
        ("bytes", 0..8, 1, "i / 2", 4010.0, true),
        ("bytes", 0..2, 1, "i + 7", 1008.0, true),
        ("bytes", 0..2, 1, "i - 1", 1001.0, true),
        ("new Uint8Array(0)", 0..1, 1, "i", 1000.0, true),
        ("new Uint8Array(3.5)", 0..4, 1, "i", 1000.0, true),
    ] {
        let (start, limit) = (bounds.start, bounds.end);
        let source = format!(
            r#"
export function run() {{
    const bytes = new Uint8Array(8);
    for (let i = 0; i < 8; i++) bytes[i] = i + 1;
    const view = {view}; const alias = view;
    let sum = 0;
    for (let i = {start}; i < {limit}; i += {step}) {{
        const value = alias[{index}];
        sum += value === undefined ? 1000 : value;
    }}
    return sum;
}}
"#
        );
        let core = perry_wit::compile_core(&source, "extents.ts")?;
        assert_eq!(
            crate::world::function_names(&core)?.contains(&"std_bytes_get"),
            checked,
            "checked byte read: {view}, {start}..{limit}, {index}"
        );
        let mut program = Program::from_wasm(core);
        let (results, _) = program.call("run", &[]);
        assert_eq!(results[0].f64(), Some(expected), "{view}: {limit}: {index}");
        assert!(results.get(1).is_none_or(|status| status.i32() == Some(0)));
    }
    Ok(())
}

#[test]
fn nonfinite_arithmetic_cannot_prove_byte_bounds() -> Result<()> {
    for expression in ["positive-positive", "positive+negative"] {
        let source = format!(
            r#"
export function run(limit:number) {{
    const bytes=new Uint8Array(2); bytes[0]=7;
    let positive=0; let negative=0;
    for(let i=0;i<limit;i++) {{ positive+=1e308; negative-=1e308; }}
    const index={expression};
    if(index<0)return -1;
    if(index>=2)return -2;
    return bytes[index]===undefined?42:bytes[index];
}}
"#
        );
        let core = perry_wit::compile_core(&source, "nonfinite-bounds.ts")?;
        assert!(crate::world::function_names(&core)?.contains(&"std_bytes_get"));
        let mut program = Program::from_wasm(core);
        assert_eq!(program.number("run", 1.0), 7.0, "{expression}");
        assert_eq!(program.number("run", 2.0), 42.0, "{expression}");
    }
    Ok(())
}
