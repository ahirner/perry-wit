//! Component exports end to end: TypeScript compiled against a WIT world, instantiated with
//! wasmtime's component model, called with WIT values (canonical ABI lift and lower).
mod bigint;
use crate::{wasi_host::Memory, world::Compiler::Standard};
use anyhow::Result;
use perry_wit::compile_for_world;
use wasmtime::{
    Engine, Store,
    component::{Component, ComponentNamedList, ComponentType, Lift, Linker, Lower, Val},
};

macro_rules! boundary {
    ($wit:literal) => {
        const WIT: &str = $wit;
        wasmtime::component::bindgen!({ inline: $wit, world: "boundary", additional_derives: [PartialEq] });
    };
}
mod flags;

#[test]
fn recursive_calls_preserve_caller_identity_and_continuations() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:calls; world boundary { export run: func(n: f64) -> f64; }",
        r#"
function fib(n: number): number {
    if (n <= 1) return n;
    return fib(n - 1) + fib(n - 2);
}
function first(n: number, x: any): any {
    if (n <= 0) return x;
    return second(n - 1, x);
}
function second(n: number, x: any): any { return first(n, x); }

export function run(n: number) {
    const a = {x: 0}, b = {y: 0};
    first(n, a).x = fib(n);
    second(n, b).y = 7;
    return a.x * 10 + b.y;
}
"#,
    )?;
    guest.check("run", (0.0,), &7.0)?;
    guest.check("run", (18.0,), &25847.0)
}

#[tokio::test(flavor = "current_thread")]
async fn async_results_cross_the_wire_after_settlement() -> Result<()> {
    boundary!(
        "package test:settlement; world boundary {
            record entry { value: f64 }
            export run: async func(n: f64) -> entry;
            export inspect: func() -> bool;
            export fail: async func() -> result<_, string>;
        }"
    );
    let engine = crate::engine::async_engine()?;
    let component = Component::new(
        &engine,
        Standard.component(
            WIT,
            "boundary",
            "boundary.ts",
            r#"
async function entry(value: number) { return {value}; }
function wrap(n: number) { return {pending: entry(n)}; }
export async function run(n: number) {
    const pending = wrap(n).pending;
    const first = await pending;
    first.value++;
    return pending;
}
export function inspect() {
    const p = run(0);
    return p === p && p !== run(0) && typeof p === "object";
}
async function reject() { throw "bad"; }
export async function fail() {
    try { return reject(); } catch { throw "caught before settlement"; }
}
"#,
        )?,
    )?;
    let mut store = Store::new(&engine, ());
    let guest = Linker::new(&engine)
        .instantiate_async(&mut store, &component)
        .await?;
    let run = guest.get_typed_func::<(f64,), (Entry,)>(&mut store, "run")?;
    let inspect = guest.get_typed_func::<(), (bool,)>(&mut store, "inspect")?;
    assert!(inspect.call_async(&mut store, ()).await?.0);
    let fail =
        guest.get_typed_func::<(), (std::result::Result<(), String>,)>(&mut store, "fail")?;
    assert_eq!(
        fail.call_async(&mut store, ()).await?.0,
        Err("bad".to_owned())
    );
    for n in [0.0, -4.25] {
        assert_eq!(
            run.call_async(&mut store, (n,)).await?.0,
            Entry { value: n + 1.0 }
        );
    }
    Ok(())
}

#[test]
fn wire_projection_checks_the_entire_return() -> Result<()> {
    let compile = || {
        Instance::compile(
            "package test:projection; world boundary {
            export empty: func() -> option<string>;
            export choose: func(first: bool, filled: bool) -> string;
            export observe: func(use-list: bool) -> string;
            type answer = result<f64, string>;
            export twice: func(x: f64) -> answer;
            export numeric: func(ok: bool) -> result<f64, f64>;
            export answers: func() -> list<answer>;
            export status: func(done: bool) -> result;
            export entries: func(ok: bool) -> list<option<f64>>;
            export pair: func() -> tuple<f64, f64>;
        }",
            r#"
function absent() { return null; }
export function empty() { return absent(); }
function part(filled: boolean) { return filled ? 1 : undefined; }
export function choose(first: boolean, filled: boolean) {
    const value = first ? part(filled) : "x";
    return typeof value;
}
export function observe(useList: boolean) {
    const f = () => useList;
    const box: any = { value: f };
    if (useList) box.value = [];
    if (!useList && box.value !== f) throw "changed identity";
    return typeof box.value;
}
export function twice(x: number) {
    if (x < 0) throw "negative";
    return x * 2;
}
export function numeric(ok: boolean) {
    if (!ok) throw 7;
    return 3;
}
export function answers() {
    return [{ ok: true, value: 3 }, { ok: false, error: "bad" }];
}
export function status(done: boolean) { return { ok: done }; }
export function entries(ok: boolean) {
    const value: any = ok ? 7 : "invalid";
    return [undefined, value, null];
}
export function pair() { return [7, 8, 9]; }
"#,
        )
    };
    let mut guest = compile()?;
    guest.check("twice", (1.25,), &Ok::<_, String>(2.5))?;
    guest.check("twice", (-1.0,), &Err::<f64, _>("negative".to_owned()))?;
    guest.check("numeric", (false,), &Err::<f64, _>(7.0))?;
    guest.check("answers", (), &vec![Ok(3.0), Err("bad".to_owned())])?;
    guest.check("status", (true,), &Ok::<(), ()>(()))?;
    guest.check("status", (false,), &Err::<(), ()>(()))?;
    guest.check("empty", (), &None::<String>)?;
    guest.check("choose", (true, false), &"undefined".to_owned())?;
    guest.check("choose", (true, true), &"number".to_owned())?;
    guest.check("choose", (false, true), &"string".to_owned())?;
    guest.check("observe", (false,), &"function".to_owned())?;
    guest.check("observe", (true,), &"object".to_owned())?;
    guest.check("entries", (true,), &vec![None, Some(7.0), None])?;
    assert!(
        guest
            .call::<_, Vec<Option<f64>>>("entries", (false,))
            .is_err()
    );
    let mut guest = compile()?;
    let pair = guest
        .instance
        .get_typed_func::<(), ((f64, f64),)>(&mut guest.store, "pair")?;
    assert!(pair.call(&mut guest.store, ()).is_err());
    Ok(())
}

#[test]
fn widened_inputs_are_mutable_until_their_return_is_checked() -> Result<()> {
    boundary!(
        "package test:updates; world boundary {
            record entry { n: f64 }
            record holder { items: list<entry> }
            export same: func(container: holder) -> bool;
            export share: func(items: list<entry>) -> list<entry>;
            export visit: func(xs: list<f64>) -> list<f64>;
            export run: func(a: list<f64>, b: list<f64>) -> tuple<list<f64>, list<f64>>;
        }"
    );
    let mut guest = Instance::compile(
        WIT,
        r#"
export function visit(xs:number[]) {
    const seen:number[]=[];
    for (const x of xs) {
        if (x === 4) continue;
        seen.push(x);
        if (x === 2) xs.push(7);
    }
    seen.push(...seen);
    return [...seen];
}
export function share(items: {n:number}[]) {
    items[0] = items[1];
    items[0].n = 7;
    return items;
}
export function same(container: {items: {n:number}[]}) {
    const item: any = container.items[0];
    item.n = "temporary";
    return item === container.items[0];
}
export function run(a: number[], b: number[]) {
    const alias: any = a;
    alias[0] = "temporary";
    a[0] = b[0];
    return [alias, b];
}
"#,
    )?;
    guest.check(
        "visit",
        (vec![2.0, 4.0, 8.0],),
        &vec![2.0, 8.0, 7.0, 2.0, 8.0, 7.0],
    )?;
    guest.check("visit", (Vec::<f64>::new(),), &Vec::<f64>::new())?;
    guest.check(
        "share",
        (vec![Entry { n: 1.0 }, Entry { n: 2.0 }],),
        &vec![Entry { n: 7.0 }, Entry { n: 7.0 }],
    )?;
    guest.check(
        "same",
        (Holder {
            items: vec![Entry { n: 1.0 }],
        },),
        &true,
    )?;
    guest.check(
        "run",
        (vec![1.0, 3.0], vec![2.0]),
        &(vec![2.0, 3.0], vec![2.0]),
    )?;
    let bad = guest.call::<_, (Vec<f64>, Vec<f64>)>("run", (vec![1.0], Vec::<f64>::new()));
    assert!(bad.is_err());
    Ok(())
}

#[test]
fn fresh_results_share_fields_only_within_their_call() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:allocation; world boundary { export run: func() -> f64; }",
        r#"
function make() { return { n: 1 }; }
function seed(cell: { n: number }) { return cell.n; }
function pair() {
    const cell = make();
    return { left: cell, right: cell, seed: seed(cell) };
}
export function run() {
    const a = pair(), b = pair();
    a.left.n = 1.5;
    b.right.n = 2;
    return a.right.n * 10 + b.left.n + a.seed;
}
"#,
    )?;
    guest.check("run", (), &18.0)
}

#[test]
fn a_capture_preserves_the_callers_returned_object() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:captures; world boundary { export run: func() -> bool; }",
        r#"
function fresh() { return { n: 1 }; }
function capture(o: any) { return () => { o.n = "x"; return o; }; }
export function run(): boolean {
    const x = fresh();
    return capture(x)() === x;
}
"#,
    )?;
    guest.check("run", (), &true)
}

#[test]
fn forwarded_closures_share_only_their_own_counter() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:captures; world boundary { export run: func(seed: f64) -> f64; }",
        r#"
function counter(n: number, offset: number) {
    return () => () => ++n + offset;
}
function via(n: number) { return counter(n, 1); }
export function run(seed: number) {
    const a = via(seed), b = via(seed + 1);
    return a()() * 100 + b()() * 10 + a()();
}
"#,
    )?;
    guest.check("run", (1.0,), &344.0)
}

#[test]
fn erased_environments_keep_their_numeric_layout() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:environments; world boundary { export run: func() -> f64; }",
        r#"
function pair() {
    let n = 1;
    return {set: (x: number) => n = x, read: () => n};
}
export function run() {
    let a = pair(), b = pair();
    a.set(2147483650);
    return a.read() + b.read();
}
"#,
    )?;
    guest.check("run", (), &2147483651.0)
}

#[test]
fn an_open_lookup_cannot_feed_the_caller_back_into_a_helper() -> Result<()> {
    boundary!("package test:receivers; world boundary { export run: func() -> f64; }");
    let mut guest = Instance::compile(
        WIT,
        r#"
        function first(xs: any[]) { return xs.flat()[0]; }
        export function run() {
            const x: any = {};
            const y = first([x]);
            y.b = { n: 4 };
            y.a = y.b;
            const list: any[] = [];
            const box = JSON.parse("{}");
            box.list = list;
            box.list.push(y.a);
            x.b.n += 1;
            return list[0].n;
        }
        "#,
    )?;
    guest.check("run", (), &5.0)
}

#[test]
fn nested_copies_preserve_direction_and_object_identity() -> Result<()> {
    boundary!(
        r#"
package test:copies;
world boundary {
    record x { x: string }
    record y { y: string }
    export run: func(a: list<x>, b: list<x>, other: list<y>) -> list<x>;
}
"#
    );
    let mut guest = Instance::compile(
        WIT,
        r#"
type X = { x: string };
function copy(dst: X[], src: X[]) { dst[0] = src[0]; }
function via(src: X[], dst: X[]) { copy(dst, src); }
function identity(xs: X[], n: number): X[] {
    return n === 0 ? xs : identity(xs, n - 1);
}
export function run(a: X[], b: X[], other: { y: string }[]) {
    a.reverse();
    other.reverse();
    const alias = identity(a, 2);
    via(b, alias);
    via(alias, a);
    return a;
}
"#,
    )?;
    let x = |v: &str| X { x: v.into() };
    guest.check(
        "run",
        (
            vec![x("first"), x("last")],
            vec![x("new")],
            vec![Y { y: "other".into() }],
        ),
        &vec![x("new"), x("first")],
    )
}

#[test]
fn push_preserves_the_declared_variant_across_payload_sources() -> Result<()> {
    boundary!(
        r#"
package test:lists;
world boundary {
    variant item { names(list<string>), label(string), bytes(list<u8>) }
    export run: func(text: string, bits: list<bool>) -> list<item>;
}
"#
    );
    let mut guest = Instance::compile(
        WIT,
        r#"
import type { Item } from './types/world';
export function run(text: string, bits: boolean[]): Item[] {
    const items: Item[] = [];
    items.push({ tag: "names", val: JSON.parse(text) });
    items.push({ tag: "names", val: bits.map(b => String(b)) });
    items.push({ tag: "bytes", val: JSON.parse("[3,240]") });
    return items;
}
"#,
    )?;
    guest.check(
        "run",
        (r#"["a"]"#, vec![false, true]),
        &vec![
            Item::Names(vec!["a".into()]),
            Item::Names(vec!["false".into(), "true".into()]),
            Item::Bytes(vec![3, 240]),
        ],
    )
}

#[test]
fn interface_object_witness_resolves_its_member_lexically() -> Result<()> {
    let wit = "package test:shadow; interface math {run:func()->u32;} world api {export math;}";
    for parameter in ["math", "other"] {
        let source = format!(
            "class Other {{value() {{return 7;}}}}
            function helper({parameter}:Other) {{return {parameter}.value();}}
            export const math={{value() {{return 1;}},run() {{return helper(new Other());}}}};"
        );
        let bytes = Standard.component(wit, "api", "shadow.ts", &source)?;
        let component = Component::new(&Engine::default(), bytes)?;
        let mut store = Store::new(component.engine(), ());
        let instance = Linker::new(component.engine()).instantiate(&mut store, &component)?;
        let math = component.get_export_index(None, "test:shadow/math");
        let run = component
            .get_export_index(math.as_ref(), "run")
            .ok_or_else(|| anyhow::anyhow!("missing math.run"))?;
        assert_eq!(
            instance
                .get_typed_func::<(), (u32,)>(&mut store, &run)?
                .call(&mut store, ())?,
            (7,)
        );
    }
    Ok(())
}

#[test]
fn wit_rooted_class_calls_specialize_methods_and_accessors() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:members; world boundary { export run:func(n:u32)->u32; export update:func()->u32; }",
        "class Box {
            constructor(value) { this.stored = value; }
            get value() { return this.stored; }
            set value(v) { this.stored = v; }
            read() { return this.value; }
            static read(box, v) { box.value = v; return box.read(); }
        }
        class Double {
            stored = 0;
            get value() { return this.stored; }
            set value(v) { this.stored = 2 * v; }
            read() { return this.value; }
        }
        let trace = 0;
        class Counter {
            count = 4;
            get value() { trace = trace * 10 + 2; return this.count; }
            set value(x) { trace = trace * 10 + 3; this.count = x; }
        }
        function receiver(c) { trace = trace * 10 + 1; return c; }
        export function update() {
            const c = new Counter();
            const before = receiver(c).value++;
            const after = ++receiver(c).count;
            return trace * 100 + before * 10 + after;
        }
        const text = Box.read(new Box(''), 'abcd');
        export function run(n) { return text.length + Box.read(new Box(0), n) + Box.read(new Double(), n); }",
    )?;
    guest.check("run", (7u32,), &25u32)?;
    guest.check("update", (), &123146u32)
}

#[test]
fn witness_instances_preserve_function_identity_and_internal_results() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:witnesses; world boundary {
            export text:func(x:string)->u32; export raw:func(x:list<u8>)->u32;
            export echo:func(x:string)->list<u8>; export same:func()->bool;
            export byte:func(x:u8)->u8; export real:func(x:f64)->f64;
            export small:func(x:u8,y:u8)->f64; export fraction:func(x:u8,y:f64)->f64;
        }",
        "function size(x) { return x.length; } export { size as text, size as raw };
         function identity(x) {return x;} export {identity as byte, identity as real};
         function add(x:number,y:number) {return x+y;} export {add as small, add as fraction};
         export function echo(x) { return x; }
         const alias = size;
         export function same() { return alias === size && typeof echo('é') === 'string'; }",
    )?;
    guest.check("text", ("é",), &1u32)?;
    guest.check("raw", ("é".as_bytes(),), &2u32)?;
    guest.check("echo", ("é",), &"é".as_bytes().to_vec())?;
    guest.check("byte", (255u8,), &255u8)?;
    guest.check("real", (1.5f64,), &1.5f64)?;
    guest.check("small", (255u8, 2u8), &257.0f64)?;
    guest.check("fraction", (255u8, 0.5f64), &255.5f64)?;
    guest.check("same", (), &true)
}

#[test]
fn structural_arguments_preserve_mutable_tuple_rows() -> Result<()> {
    for argument in ["", "<Array<[number | null, string]>>"] {
        let mut guest = Instance::compile(
            "package test:rows; world boundary { export run: func(present: bool) -> option<f64>; }",
            &format!(
                r#"
                function items<T>(x: {{ label: string, items: T }}): T {{ return x.items }}
                export function run(present: boolean) {{
                    const rows: Array<[number | null, string]> = []
                    const alias = items{argument}({{ items: rows, label: "input" }})
                    alias.push([present ? 7 : null, "row"])
                    return rows[0][0]
                }}
            "#
            ),
        )?;
        guest.check("run", (true,), &Some(7.0f64))?;
        guest.check("run", (false,), &None::<f64>)?;
    }
    Ok(())
}

#[test]
fn witness_context_types_empty_list_returns() -> Result<()> {
    for (compiler, tier) in [
        (Standard, "task"),
        (crate::world::Compiler::MemoryChecked, "instance"),
    ] {
        let compiled = compiler.compile(
            "package test:empty; world api {export empty:func()->list<string>; export numbers:func()->list<u32>;}",
            "api",
            "empty.js",
            "export function empty() {return [];} export {empty as numbers};",
        )?;
        assert!(
            compiled
                .allocation_report
                .lines()
                .next()
                .unwrap()
                .contains(tier)
        );
        let (mut store, instance) =
            crate::world::instantiate(&Engine::default(), &compiled.component.unwrap().stripped)?;
        let empty = instance.get_typed_func::<(), (Vec<String>,)>(&mut store, "empty")?;
        assert!(empty.call(&mut store, ())?.0.is_empty());
        let numbers = instance.get_typed_func::<(), (Vec<u32>,)>(&mut store, "numbers")?;
        assert!(numbers.call(&mut store, ())?.0.is_empty());
    }
    Ok(())
}

#[test]
fn included_worlds_share_types_and_preserve_selected_exports() -> Result<()> {
    let wit = r#"
package test:world-selection;
interface shared {
  record value { count: u32, label: string }
}
world base {
  use shared.{value};
  export snapshot: func(count: u32) -> value;
}
world composed {
  include base;
  export double: func(count: u32) -> u32;
}
"#;
    let source = "
interface Value { count: number; label: string }
export function snapshot(count: number) { return { count, label: 'snapshot' }; }
export function double(count: number) { return count * 2; }
";
    let engine = Engine::default();
    for world in ["base", "composed"] {
        let bytes = Standard.component(wit, world, "selection.ts", source)?;
        let (mut store, instance) = crate::world::instantiate(&engine, &bytes)?;
        let snapshot = instance.get_func(&mut store, "snapshot").unwrap();
        let mut result = [Val::Bool(false)];
        snapshot.call(&mut store, &[Val::U32(7)], &mut result)?;
        assert_eq!(
            result[0],
            Val::Record(vec![
                ("count".into(), Val::U32(7)),
                ("label".into(), Val::String("snapshot".into()))
            ])
        );
        let double = instance.get_func(&mut store, "double");
        assert_eq!(double.is_some(), world == "composed");
        if let Some(double) = double {
            double.call(&mut store, &[Val::U32(7)], &mut result)?;
            assert_eq!(result[0], Val::U32(14));
        }
    }
    Ok(())
}

#[test]
fn unbound_exports_do_not_require_async_hosts() -> Result<()> {
    let mut component = Instance::compile(
        "package test:reachability; world boundary {export run:func()->result<u32>;}",
        r#"
        function initial(n:number):number { if(n <= 0) return 7; return initial(n - 1) + 1; }
        const state = { ...{ count: initial(3) } };
        export function run() {
            const ready: any = Promise.resolve(1);
            return typeof ready.then === "function" ? ++state.count : 0;
        }
        export async function unused() { console.log('not in this world'); }
        "#,
    )?;
    component.check("run", (), &Ok::<u32, ()>(11))?;
    component.check("run", (), &Ok::<u32, ()>(12))?;
    Ok(())
}

#[test]
fn indirect_parameters_lift_nested_values_and_release_storage() -> Result<()> {
    boundary!(
        "package test:indirect; world boundary {record input {n:u64,i:option<string>,h:string,g:string,f:string,e:string,d:string,c:string,b:string,a:string} export run:func(value:input)->string; export echo:func(value:input)->input;}"
    );
    let mut component = Instance::compile(
        WIT,
        "import type { Input } from './types/world'; export function run(value:Input) {return value.a+value.b+value.c+value.d+value.e+value.f+value.g+value.h+value.i+String(value.n);} export function echo(value:Input) {return value;}",
    )?;
    let value = Input {
        a: "a".into(),
        b: "b".into(),
        c: "c".into(),
        d: "d".into(),
        e: "e".into(),
        f: "f".into(),
        g: "g".into(),
        h: "h".into(),
        i: Some("🙂".into()),
        n: u64::MAX,
    };
    component.check("echo", (&value,), &value)?;
    let expected = "abcdefgh🙂18446744073709551615".to_owned();
    for _ in 0..1000 {
        component.check("run", (&value,), &expected)?;
    }
    assert!(component.store.data().peak <= 131072);
    Ok(())
}

boundary!(
    r#"
package test:boundary;
world boundary {
  record point { y-coord: f64, x: f64 }
  record summary { count: u32, total: f64, label: string, positive: list<bool> }
  export scale: func(p: point, factor: f64) -> point;
  export describe: func(name: string, values: list<f64>) -> summary;
  export count: func(items: list<string>) -> u32;
  export greet: func(name: string) -> string;
  export negate: func(flag: bool) -> bool;
  export wide: func(a: s64, b: u8, c: f32) -> f64;
  export nested: func(rows: list<list<f64>>) -> list<f64>;
}
"#
);

const SOURCE: &str = r#"
interface Point { x: number; yCoord: number }
interface Summary { count: number; total: number; label: string; positive: boolean[] }
export function scale(p: Point, factor: number) {
  return { x: p.x * factor, yCoord: p.yCoord * factor };
}
export function describe(name: string, values: number[]) {
  let total = 0;
  const positive: boolean[] = [];
  for (let i = 0; i < values.length; i++) {
    total = total + values[i];
    positive.push(values[i] > 0);
  }
  return { count: values.length, total: total, label: name + "!", positive: positive };
}
export function count(items: string[]) {
  let n = 0;
  for (let i = 0; i < items.length; i++) {
    n = n + items[i].length;
  }
  return n;
}
export function greet(name: string) {
  return "héllo " + name;
}
export function negate(flag: boolean) {
  return !flag;
}
export function wide(a: bigint, b: number, c: number) {
  return Number(a) + b + c;
}
export function nested(rows: number[][]) {
  const sums: number[] = [];
  for (let i = 0; i < rows.length; i++) {
    const row = rows[i];
    let sum = 0;
    for (let j = 0; j < row.length; j++) {
      sum = sum + row[j];
    }
    sums.push(sum);
  }
  return sums;
}
"#;

struct Instance {
    store: Store<Memory>,
    instance: wasmtime::component::Instance,
}

#[test]
fn list_views_preserve_density_and_stored_values() -> Result<()> {
    let mut component = Instance::compile(
        "package test:lists; world boundary {
            export optional: func() -> list<option<f64>>;
            export required: func() -> list<f64>;
            export strings: func() -> list<option<string>>;
            export sorted: func(values: list<f64>) -> list<f64>;
            export contains: func(values: list<string>) -> bool;
            export snapshot: func(values: list<string>) -> bool;
        }",
        r#"
        export function optional() { return [, 3, undefined, , 1]; }
        export function required():number[] { return [, 3]; }
        export function strings() { return [, 'a', undefined]; }
        export function sorted(values: number[]): number[] {
            const copy = [...values];
            copy.sort();
            return copy.concat(values.toSorted((a, b) => b - a));
        }
        export function contains(values: string[]): boolean {
            const item = values.length ? "x" : null;
            delete values[0];
            const dense = [item];
            const sets = new Map<number, Set<string | null>>();
            sets.set(0, new Set(dense));
            return sets.get(0)?.has(item) ?? false;
        }
        function hasKey(values: string[]): boolean { return new Set(values).has("x"); }
        export function snapshot(values: string[]): boolean {
            const keys = [...new Map<string, number>().keys()];
            const before = new Set(keys);
            keys.push(JSON.parse('"x"'));
            return !before.has("x") && hasKey(values);
        }
        "#,
    )?;
    component.check(
        "optional",
        (),
        &vec![None, Some(3.0f64), None, None, Some(1.0)],
    )?;
    component.check("strings", (), &vec![None, Some("a".to_owned()), None])?;
    component.check(
        "sorted",
        (vec![3.0f64, 1., 2.],),
        &vec![1.0f64, 2., 3., 3., 2., 1.],
    )?;
    component.check("contains", (vec!["x"],), &true)?;
    component.check("contains", (Vec::<String>::new(),), &true)?;
    component.check("snapshot", (vec!["x"],), &true)?;
    component.check("snapshot", (vec!["y"],), &false)?;
    let required = component
        .instance
        .get_typed_func::<(), (Vec<f64>,)>(&mut component.store, "required")?;
    assert!(required.call(&mut component.store, ()).is_err());
    Ok(())
}

#[test]
fn persistent_aliases_share_one_layout_across_specialized_exports() -> Result<()> {
    let mut component = Instance::compile(
        "package test:persistent; world boundary {
            export write-next: func(key: u32) -> f64;
            export overwrite: func(value: f64) -> f64;
            export read-key: func(key: u32) -> f64;
        }",
        include_str!("../../../crates/conformance/cases/persistent_aggregates.ts"),
    )?;
    let wide = f64::from(u32::MAX) + 1.0;
    component.check("write-next", (u32::MAX,), &wide)?;
    component.check("read-key", (u32::MAX,), &wide)?;
    component.check("overwrite", (0.5,), &0.5)?;
    component.check("write-next", (0u32,), &1.0)?;
    component.check("read-key", (u32::MAX,), &0.5)?;
    component.check("overwrite", (-0.0,), &-0.0)?;
    let stored = component.call::<_, f64>("read-key", (0u32,))?;
    assert_eq!(stored.to_bits(), (-0.0f64).to_bits());
    Ok(())
}

#[test]
fn record_fields_survive_inheritance_and_intersections() -> Result<()> {
    boundary!(
        r#"package test:geometry;
        world boundary {
            record point { x: f64 }
            type position = point;
            export describe: func(p: position) -> string;
            export squared-lengths: func() -> list<f64>;
            export label: func() -> string;
        }"#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
        import type { Position as BasePoint } from './types/world.d.ts';
        interface NamedPoint extends BasePoint { name: string }
        export function describe(p: BasePoint): string {
            const named: NamedPoint = { x: p.x, name: 'origin' };
            return named.name + ':' + named.x;
        }

        type Id = string;
        type User = Id & { __brand: "user" };
        type Brand<T, B> = { readonly kind: B } & T;
        function format(user: User, cents: Brand<number, "cents">) {
            return user.toUpperCase() + (cents + 1);
        }
        export function label() { return format("x" as User, 41 as Brand<number, "cents">); }

        interface Vector { x: number; y: number }
        type X = Pick<Vector, "x">;
        function squared<T extends Vector>(v: Readonly<Partial<T> & X>) {
            const y = v.y ?? 0;
            return v.x * v.x + y * y;
        }
        function move(v: X & Partial<Vector>) {
            v.x += 2;
            v.y = 4;
        }
        export function squaredLengths() {
            const point = { x: 3 };
            const before = squared<Vector>(point);
            move(point);
            return [before, squared<Vector>({ x: 3, y: 4 }), point.x, squared<Vector>(point)];
        }
        "#,
    )?;
    component.check("label", (), &String::from("X42"))?;
    component.check("squared-lengths", (), &vec![9.0f64, 25.0, 5.0, 41.0])?;
    component.check("describe", (&Point { x: 2.5 },), &"origin:2.5".to_owned())
}

#[test]
fn the_same_option_can_be_optional_or_nullable_in_guest_code() -> Result<()> {
    boundary!(
        "package test:absence;
        world boundary {
            record item { display-name: option<string> }
            export inspect: func(first: list<item>, second: item) -> string;
            export read: func(value: item) -> string;
        }"
    );
    let mut guest = Instance::compile(
        WIT,
        r#"
type Entry = { displayName?: string };
export function inspect(first: Entry[], second: { displayName: string | null }) {
    return JSON.stringify([first, second]);
}
export function read(value: Entry) { return value.displayName; }
"#,
    )?;
    let missing = Item { display_name: None };
    let present = Item {
        display_name: Some("X".into()),
    };
    guest.check(
        "inspect",
        (&[missing.clone(), present.clone()][..], &missing),
        &r#"[[{},{"displayName":"X"}],{"displayName":null}]"#.to_owned(),
    )?;
    guest.check("read", (&present,), &"X".to_owned())?;
    assert!(guest.call::<_, String>("read", (&missing,)).is_err());
    Ok(())
}

#[test]
fn list_elements_widen_required_fields_at_the_wit_boundary() -> Result<()> {
    boundary!(
        r#"package test:projection;
interface types { record entry { name: option<string> } }
world boundary { use types.{entry}; export entries: func() -> list<entry>; }"#
    );
    for declaration in [
        "interface Entry { name?: string }",
        "import type { Entry } from 'test:projection/types';",
    ] {
        for expression in [r#"[make("x")]"#, r#"["x"].map(make)"#] {
            let source = format!(
                r#"
                {declaration}
                function make(name: string): {{ name: string }} {{ return {{ name }} }}
                export function entries(): Entry[] {{ return {expression} }}
            "#
            );
            let mut guest = Instance::compile(WIT, &source)?;
            guest.check(
                "entries",
                (),
                &vec![Entry {
                    name: Some("x".into()),
                }],
            )?;
        }
    }
    Ok(())
}

#[test]
fn named_list_callbacks_preserve_wit_record_fields() -> Result<()> {
    boundary!(
        r#"package test:tracks;
interface types {
  record track { title: string, artist: string }
  record entry { name: option<string>, tracks: list<track> }
}
world boundary {
  use types.{track, entry};
  type playlist = list<track>;
  export entries: func() -> list<entry>;
  export replace: func() -> string;
  export describe: func(tracks: playlist, rename: bool) -> string;
}"#
    );
    let source = r#"
import type { Playlist } from './types/world';
import type { Entry } from 'test:tracks/types';
interface Row { key: string }
interface Lookup { index: Map<string, Row> }
function index(rows: Row[]) { return new Map(rows.map(row => [row.key, row] as const)); }
function lookupFor(rows: Row[]): Lookup { return { index: index(rows) }; }
function read(value: Lookup) { return value.index.get("x")?.key ?? "none"; }
export function replace() {
    const rows: Row[] = [{key: "x"}];
    const lookup = lookupFor(rows);
    const other: Row[] = [{key: "changed"}];
    index(other).set("x", other[0]);
    const before = read(lookup);
    const saved = lookup.index.get("x");
    lookup.index.set("x", other[0]);
    if (saved !== rows[0] || lookup.index.get("x") !== other[0]) return "wrong identity";
    const table = index(rows);
    table.set("y", {key: "added"});
    const ordered: Row[] = [...table.values()].toSorted((a, b) => a.key.localeCompare(b.key));
    if (ordered[0].key !== "added" || ordered[1] !== saved) return "wrong entry";
    return before + ":" + read(lookup) + ":" + saved?.key;
}

interface Song { title: string; artist: string }
interface Present { name: string; tracks: Song[] }
function make(name: string): Present { return { name, tracks: [{title: name, artist: 'quartet'}] }; }
export function entries(): Entry[] { return ['dawn'].map(make); }
function byTitle<T extends {title: string}>(rows: T[]): Map<string, T> {
  return new Map(rows.map(row => [row.title, row] as const));
}
export function describe(tracks: Playlist, rename: boolean): string {
  const first = tracks.find(track => track.title.length > 0);
  if (first === undefined) return "";
  const table = byTitle(tracks);
  table.set("added", { title: "added", artist: first.artist });
  const ordered: Playlist = [...table.values()].toSorted((a, b) => a.title.localeCompare(b.title));
  if (ordered[0].title !== "added" || ordered[1] !== first) return "wrong track";
  const result = rename ? { ...first, title: "remix" } : first;
  return result.title + "/" + result.artist;
}"#;
    let mut component = Instance::compile(WIT, source)?;
    let tracks = vec![Track {
        title: "dawn".into(),
        artist: "quartet".into(),
    }];
    component.check("replace", (), &"x:changed:x".to_owned())?;
    component.check(
        "entries",
        (),
        &vec![Entry {
            name: Some("dawn".into()),
            tracks: tracks.clone(),
        }],
    )?;
    for (rename, expected) in [(false, "dawn/quartet"), (true, "remix/quartet")] {
        component.check("describe", (&tracks, rename), &expected.to_owned())?;
    }
    component.check("describe", (Vec::<Track>::new(), false), &String::new())
}

#[test]
fn exact_integer_transport_in_nested_results_and_options() -> Result<()> {
    boundary!(
        r#"package test:integers;
world boundary {
  record packet { signed: s64, unsigned: u64, optional: option<u64> }
  record point { x: s64, y: u32 }
  export echo: func(value: packet) -> result<packet, string>;
  export on-axis: func(x: option<f64>) -> option<point>;
  export extremes: func() -> list<s64>;
  export describe-wide: func(value: u64) -> string;
  export throw-wide: func(value: s64) -> result<s64, s64>;
}"#
    );
    let source = r#"
import type { Point } from './types/world';
interface Packet { signed: bigint; unsigned: bigint; optional: bigint | undefined }
type Answer = { ok: true; value: Packet } | { ok: false; error: string };
export function echo(value: Packet) {
  if (value.signed === -9223372036854775808n && value.unsigned === 18446744073709551615n) {
    return { ok: true, value: value };
  }
  return { ok: false, error: 'wrong bits' };
}
export function extremes() { return [-9223372036854775808n, -1n, 0n, 9223372036854775807n]; }
export function onAxis(x: number | null): Point | null {
  const point: Point | null = x !== null ? { x: BigInt(x), y: 0 } : null;
  return point;
}
export function describeWide(value: bigint) { return typeof value + ':' + String(value); }
export function throwWide(value: bigint): bigint { throw -value; }
"#;
    let mut instance = Instance::compile(WIT, source)?;
    for optional in [None, Some(9_007_199_254_740_993)] {
        let packet = Packet {
            signed: i64::MIN,
            unsigned: u64::MAX,
            optional,
        };
        assert_eq!(
            instance.call::<_, Result<Packet, String>>("echo", (&packet,))?,
            Ok(packet)
        );
    }
    instance.check("extremes", (), &vec![i64::MIN, -1, 0, i64::MAX])?;
    for x in [None, Some(-1), Some(2)] {
        instance.check(
            "on-axis",
            (x.map(|x| x as f64),),
            &x.map(|x| Point { x, y: 0 }),
        )?;
    }
    instance.check(
        "describe-wide",
        (u64::MAX,),
        &"bigint:18446744073709551615".to_owned(),
    )?;
    instance.check(
        "throw-wide",
        (9_007_199_254_740_993i64,),
        &Err::<i64, _>(-9_007_199_254_740_993i64),
    )?;
    Ok(())
}

impl Instance {
    fn new() -> Result<Self> {
        Self::compile(WIT, SOURCE)
    }

    fn compile(wit: &str, source: &str) -> Result<Self> {
        let engine = Engine::default();
        let component = Component::new(
            &engine,
            Standard.component(wit, "boundary", "boundary.ts", source)?,
        )?;
        let mut store = Store::new(&engine, Memory::default());
        store.limiter(|memory| memory);
        let instance = Linker::new(&engine).instantiate(&mut store, &component)?;
        Ok(Instance { store, instance })
    }

    fn check<P, R>(&mut self, name: &str, args: P, expected: &R) -> Result<()>
    where
        P: ComponentNamedList + Lower,
        R: ComponentType + Lift + std::fmt::Debug + PartialEq,
    {
        assert_eq!(&self.call::<P, R>(name, args)?, expected, "{name}");
        Ok(())
    }

    fn call<P, R>(&mut self, name: &str, args: P) -> Result<R>
    where
        P: ComponentNamedList + Lower,
        R: ComponentType + Lift,
    {
        let run = self
            .instance
            .get_typed_func::<P, (R,)>(&mut self.store, name)?;
        Ok(run.call(&mut self.store, args)?.0)
    }
}

#[test]
fn canonical_inputs_survive_their_call_and_collectible_churn() -> Result<()> {
    let mut component = Instance::compile(
        r#"
package test:owners;
world boundary {
    export remember: func(text: string, bytes: list<u8>) -> result<u32>;
    export recall: func(n: u32) -> result<string>;
    export bytes: func() -> result<list<u8>>;
}
"#,
        r#"
const items: { text: string }[] = [];
for (let i = 0; i < 200; i++) items.push({ text: "item " + i });
let saved = "";
let data = new Uint8Array(0);
export function remember(text: string, bytes: Uint8Array): number {
    if (items.length !== 200) throw new Error("init missing");
    saved = text.slice(1); data = bytes.subarray(1); data[0] = 255;
    return data.length;
}
export function recall(n: number) {
    let last = "";
    for (let i = 0; i < n; i++) last = "temporary:" + i;
    return saved + ":" + data[0] + ":" + last;
}
export function bytes() { return data; }
"#,
    )?;
    component.check("remember", ("!hé🙂", &[1u8, 2, 3][..]), &Ok::<u32, ()>(2))?;
    component.check(
        "recall",
        (200_000u32,),
        &Ok::<_, ()>("hé🙂:255:temporary:199999".to_owned()),
    )?;
    component.check("bytes", (), &Ok::<_, ()>(vec![255u8, 3]))?;
    Ok(())
}

#[test]
fn utf8_strings_lower_to_nested_byte_lists() -> Result<()> {
    boundary!(
        r#"
package test:bytes;
world boundary {
    record payload { text: list<u8>, parts: list<list<u8>> }
    export encode: func(text: string) -> payload;
}

"#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
interface Payload { text: string; parts: string[] }
export function encode(text: string) { return { text, parts: [text, "é🙂"] }; }
"#,
    )?;
    component.check(
        "encode",
        ("a✓",),
        &Payload {
            text: "a✓".as_bytes().to_vec(),
            parts: vec!["a✓".as_bytes().to_vec(), "é🙂".as_bytes().to_vec()],
        },
    )?;
    Ok(())
}

/// A WIT record value from `(field, value)` pairs, and repeated calls on one instance release their memory.
#[test]
fn records_strings_lists_and_scalars_cross_the_boundary() -> Result<()> {
    let mut component = Instance::new()?;
    component.check(
        "scale",
        (
            &Point {
                x: 1.5,
                y_coord: -2.0,
            },
            4.0,
        ),
        &Point {
            x: 6.0,
            y_coord: -8.0,
        },
    )?;
    component.check(
        "describe",
        ("sum ✓", &[1.0, -2.5, 4.0][..]),
        &Summary {
            count: 3,
            total: 2.5,
            label: "sum ✓!".into(),
            positive: vec![true, false, true],
        },
    )?;
    // `.length` counts Unicode scalars: both "🙂" and "é" have length one.
    component.check("count", (&["ab", "🙂", "é", ""][..],), &4u32)?;
    component.check("greet", ("wörld",), &"héllo wörld".to_owned())?;
    component.check("negate", (true,), &false)?;
    component.check("wide", (-5i64, 200u8, 0.5f32), &195.5f64)?;
    component.check(
        "nested",
        (&[vec![1.0, 2.0], vec![], vec![-3.0]][..],),
        &vec![3.0, 0.0, -3.0],
    )?;
    let numbers: Vec<_> = (0..20_000).map(f64::from).collect();
    for _ in 0..3 {
        component.call::<_, Summary>("describe", ("warm", &numbers))?;
    }
    let before = component.store.data().peak;
    for _ in 0..50 {
        component.call::<_, Summary>("describe", ("again", &numbers))?;
    }
    assert_eq!(
        component.store.data().peak,
        before,
        "memory grew across tasks"
    );
    Ok(())
}

#[test]
fn tagged_results_options_and_enums_cross_nested_boundaries() -> Result<()> {
    boundary!(
        r#"
package test:sums;
world boundary {
    type answer = result<f64, string>;
    type nothing = result;
    enum color { red, blue }
    record packet { answer: answer, color: color, note: option<string>, history: list<answer> }
    export inspect: func(value: packet) -> packet;
    export make: func(ok: bool) -> answer;
    export finish: func(ok: bool) -> nothing;
}
"#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
import type { Answer, Nothing, Packet } from './types/world';
export function inspect(value: Packet) { return value; }
export function make(ok: boolean) { if (ok) return { ok: true, value: 42 }; return { ok: false, error: "failed" }; }
export function finish(ok: boolean) { if (ok) return { ok: true }; return { ok: false }; }
"#,
    )?;
    let ok = Ok::<_, String>(42.0);
    let err = Err::<f64, _>("failed".to_owned());
    for note in [None, Some("note".to_owned())] {
        let packet = Packet {
            answer: err.clone(),
            color: Color::Blue,
            note,
            history: vec![ok.clone(), err.clone()],
        };
        component.check("inspect", (&packet,), &packet)?;
    }
    component.check("make", (true,), &ok)?;
    component.check("make", (false,), &err)?;
    component.check("finish", (true,), &Ok::<(), ()>(()))?;
    component.check("finish", (false,), &Err::<(), ()>(()))?;
    Ok(())
}

#[test]
fn completion_results_map_returns_and_checked_throws() -> Result<()> {
    let mut component = Instance::compile(
        r#"
package test:completion;
world boundary {
    export run: func(fail: bool) -> result<string, string>;
    export nothing: func(fail: bool) -> result;
    export queued: func(fail: bool) -> result<list<string>, string>;
    export dynamic: func(text: string) -> result<string, string>;
}
"#,
        r#"
export function run(fail: boolean) { if (fail) throw "failed"; return "done"; }
export function nothing(fail: boolean) { if (fail) throw 3; }
export function queued(fail: boolean) {
    const values = ["start"];
    Promise.resolve("done").then(value => {
        values.push(value);
        try { throw "other"; } catch {}
    });
    if (fail) throw "before " + values[0];
    return values;
}
export function dynamic(text: string) { return JSON.parse(text); }
"#,
    )?;
    component.check("run", (false,), &Ok::<_, String>("done".to_owned()))?;
    component.check("run", (true,), &Err::<String, _>("failed".to_owned()))?;
    component.check(
        "queued",
        (false,),
        &Ok::<Vec<String>, String>(vec!["start".into(), "done".into()]),
    )?;
    component.check(
        "queued",
        (true,),
        &Err::<Vec<String>, String>("before start".into()),
    )?;
    component.check("nothing", (false,), &Ok::<(), ()>(()))?;
    component.check("nothing", (true,), &Err::<(), ()>(()))?;
    for (text, expected) in [
        (r#""done""#, Ok("done".to_owned())),
        (r#"{"ok":true,"value":"done"}"#, Ok("done".to_owned())),
        (r#"{"ok":false,"error":"failed"}"#, Err("failed".to_owned())),
    ] {
        component.check("dynamic", (text,), &expected)?;
    }
    Ok(())
}

#[test]
fn recursive_wit_input_accepts_strings_and_mutable_bytes() -> Result<()> {
    boundary!(
        r#"
package test:input;
world boundary {
    record payload { text: list<u8>, parts: list<list<u8>> }
    export encode: func(text: string, bytes: list<u8>, text-first: bool) -> payload;
    export regular: func(bytes: list<u8>) -> payload;
    export nested: func(text: string) -> list<u8>;
}
"#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
import type { Payload, PayloadInput, WitInput } from './types/world';
interface Ordinary { text: Uint8Array; parts: Uint8Array[] }
interface Link { data: Uint8Array; next?: Link }
function head(link: WitInput<Link>): WitInput<Uint8Array> { return link.next ? link.next.data : link.data; }
export function nested(text: string) { return text.length ? head({data: "root", next: {data: text}}) : head({data: "root"}); }
function ordinary(value: Ordinary): WitInput<Payload> { return value; }
export function regular(bytes: Uint8Array) {
    const record: Ordinary = {text: bytes, parts: [bytes]};
    return ordinary(record);
}
function make(text: string, bytes: Uint8Array, textFirst: boolean): WitInput<Payload> {
    let selected: WitInput<Uint8Array> = bytes;
    if (textFirst) selected = text;
    return { text: selected, parts: [text, bytes] };
}
export function encode(text: string, bytes: Uint8Array, textFirst: boolean) {
    return make(text, bytes, textFirst);
}
"#,
    )?;
    let bytes = |text: &str| text.as_bytes().to_vec();
    component.check("nested", ("leaf",), &bytes("leaf"))?;
    component.check("nested", ("",), &bytes("root"))?;
    component.check(
        "regular",
        ("é🙂".as_bytes(),),
        &Payload {
            text: bytes("é🙂"),
            parts: vec![bytes("é🙂")],
        },
    )?;
    for text_first in [true, false] {
        component.check(
            "encode",
            ("é🙂", b"xyz".as_slice(), text_first),
            &Payload {
                text: bytes(if text_first { "é🙂" } else { "xyz" }),
                parts: vec![bytes("é🙂"), bytes("xyz")],
            },
        )?;
    }
    Ok(())
}

#[test]
fn typed_json_decodes_closed_native_records_and_dense_arrays() -> Result<()> {
    boundary!(
        r#"
package test:json;
world boundary {
    record fields { names: list<string>, title: string, ok: bool, bytes: list<u8>, digits: list<u8> }
    record packet { bytes: list<u8>, parts: list<list<u8>> }
    record named { name: option<string>, bytes: option<list<u8>> }
    export decode: func(text: string) -> result<string, string>;
    export fields: func(text: string) -> fields;
    export packet: func(text: string) -> packet;
    export maybe: func(text: string) -> option<list<u8>>;
    export label: func(text: string) -> option<string>;
    export named: func(text: string) -> named;
    export value: func(text: string) -> string;
    export kind: func(text: string) -> string;
    export view: func(count: u32) -> list<u8>;
    export pair: func(text: string) -> tuple<list<u8>, string>;
}
"#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
// An unannotated export converts each JSON-typed part of its result to its WIT type.
export function fields(text: string) {
    const raw = JSON.parse(text);
    return { names: raw.names, title: raw.title, ok: raw.ok, bytes: raw.bytes, digits: [1, 2] };
}
// The conversion applies to the export's result only, so an internal call reads the parsed
// value.
export function value(text: string) { return JSON.parse(text); }
export function kind(text: string): string { return typeof value(text); }
// A dynamic `list<u8>` part may hold a byte view as well as an array.
export function view(count: number) { const bytes: any = new Uint8Array(count); return bytes; }
// A wholly dynamic result converts its `list<u8>` parts in records, lists and options.
export function packet(text: string) { return JSON.parse(text); }
export function maybe(text: string) { return JSON.parse(text); }
export function pair(text: string) { return JSON.parse(text); }
// `null`, `undefined` and a missing property are the absent option value.
export function label(text: string) { return JSON.parse(text).label; }
export function named(text: string) { return JSON.parse(text); }
interface Row { count: number; label: string; active: boolean; optional: number | null | undefined }
interface Document { rows: Row[]; title: string }
export function decode(text: string) {
    try {
        const raw = JSON.parse(text);
        const decoded: Document = raw;
        if (decoded.rows.length > 0) decoded.rows[0].count = 99;
        const again: Document = raw;
        return JSON.stringify(decoded) + ":" + JSON.stringify(again);
    } catch (e) { throw "invalid schema"; }
}
"#,
    )?;
    let good = r#"{"rows":[{"count":1,"label":"é","active":true}],"title":"ok"}"#;
    component.check("decode", (good,), &Ok::<_, String>(r#"{"rows":[{"count":99,"label":"é","active":true}],"title":"ok"}:{"rows":[{"count":1,"label":"é","active":true}],"title":"ok"}"#.to_owned()))?;
    let invalid_schema = Err::<String, _>("invalid schema".to_owned());
    for invalid in [
        "null",
        "[]",
        "{}",
        r#"{"rows":{},"title":"x"}"#,
        r#"{"rows":[{"count":null,"label":"x","active":true}],"title":"x"}"#,
        r#"{"rows":[{"count":1,"label":false,"active":true}],"title":"x"}"#,
    ] {
        component.check("decode", (invalid,), &invalid_schema)?;
    }
    let fields = Fields {
        names: vec!["a".into(), "é".into()],
        title: "hé".into(),
        ok: true,
        bytes: "hé".as_bytes().to_vec(),
        digits: vec![1, 2],
    };
    component.check(
        "fields",
        (r#"{"names":["a","é"],"title":"hé","ok":true,"bytes":[104,195,169]}"#,),
        &fields,
    )?;
    component.check("value", (r#""s""#,), &"s".to_owned())?;
    component.check("kind", ("42",), &"number".to_owned())?;
    component.check("view", (2u32,), &vec![0u8, 0])?;
    let packet = Packet {
        bytes: vec![1, 2],
        parts: vec![vec![3], vec![4, 5]],
    };
    component.check(
        "packet",
        (r#"{"bytes":[1,2],"parts":[[3],[4,5]]}"#,),
        &packet,
    )?;
    component.check("maybe", ("[6]",), &Some(vec![6u8]))?;
    component.check("pair", (r#"[[1,2],"x"]"#,), &(vec![1u8, 2], "x".to_owned()))?;
    component.check("maybe", ("null",), &None::<Vec<u8>>)?;
    component.check("label", (r#"{"label":"é"}"#,), &Some("é".to_owned()))?;
    for absent in ["{}", r#"{"label":null}"#] {
        component.check("label", (absent,), &None::<String>)?;
    }
    for (text, name, bytes) in [
        (
            r#"{"name":"n","bytes":[1]}"#,
            Some("n".to_owned()),
            Some(vec![1u8]),
        ),
        ("{}", None, None),
        (r#"{"name":null}"#, None, None),
    ] {
        component.check("named", (text,), &Named { name, bytes })?;
    }
    // The conversion reaches array elements, and an adapted export alone still runs the
    // top-level statements before its first call.
    let mut adapted = Instance::compile(
        "package test:json-elements; world boundary { export run: func() -> list<f64>; }",
        "const parsed = JSON.parse('[1, 2]'); export function run() { return [...parsed]; }",
    )?;
    adapted.check("run", (), &vec![1.0f64, 2.0])?;
    Ok(())
}

#[test]
fn mixed_callbacks_keep_their_own_environments_and_return_aliases() -> Result<()> {
    let mut component = Instance::compile(
        r#"
package test:dispatch;
world boundary {
    export select: func(left: bool) -> f64;
    export listing: func() -> list<f64>;
}
"#,
        r#"
export function select(left: boolean) {
    const a = { n: 2 }, b = { n: 3 };
    const choose = left ? (() => a) : (() => b);
    const selected = choose();
    selected.n++;
    return 10 * a.n + b.n;
}
export function listing() {
    const values = [1, 2];
    Object.defineProperty(values, 0, { get() { return 5; } });
    Object.defineProperty(values, 1, { get() { return 6; } });
    return values;
}
"#,
    )?;
    component.check("select", (true,), &33.0f64)?;
    component.check("select", (false,), &24.0f64)?;
    component.check("listing", (), &vec![5.0f64, 6.0])
}

#[test]
fn a_descriptor_only_changes_observations_reachable_from_its_owner() -> Result<()> {
    let wit = "package test:accessors; world boundary { export run: func() -> list<f64>; }";
    let source = r#"
export function run() {
    const xs = [1, 2];
    let total = 0;
    for (let i = 0; i < xs.length; i++) total += xs[i];
    return [total];
}
"#;
    let unused = r#"
function unused(obj: any, key: string) {
    Object.defineProperty(obj, key, { get() { return 7; } });
}
"#;
    let compile = |s: &str| Standard.component(wit, "boundary", "boundary.ts", s);
    assert!(compile(source)? == compile(&format!("{source}{unused}"))?);

    let mut guest = Instance::compile(
        wit,
        r#"
function install(object: any, value: number) {
    Object.defineProperty(object, "x", { get() { return value; } });
}
export function run() {
    const source = { row: { x: 1 } }, clone = structuredClone(source);
    install(clone.row, 7);
    return [clone.row.x, source.row.x];
}
"#,
    )?;
    guest.check("run", (), &vec![7.0f64, 1.0])
}

#[test]
fn an_accessor_is_observed_by_guest_reads_and_exported_list_elements() -> Result<()> {
    let mut component = Instance::compile(
        r#"
package test:accessors;
world boundary {
    export read: func() -> f64;
    export listing: func() -> list<f64>;
    export receiver: func(delta: f64) -> f64;
    export invalid: func() -> list<f64>;
}
"#,
        r#"
function cells() {
    const values = [1, 2], alias = values;
    Object.defineProperty(alias, 0, { get() { return 5; } });
    return values;
}
export function read() { return cells()[0]; }
export function listing() { return cells(); }
export function receiver(delta: number) {
    const target = { x: 1, n: 0 }, other = { n: 8 };
    Object.defineProperty(target, "x", {
        get() { return this.n; },
        set(value: number) { this.n = value + delta; }
    });
    if (!Reflect.set(target, "x", 5, other)) return -1;
    target.x++;
    return 10 * target.n + Reflect.get(target, "x", other);
}
export function invalid() {
    const values = [1];
    Object.defineProperty(values, 0, { get() { return "invalid"; } });
    return values;
}
"#,
    )?;
    component.check("read", (), &5.0f64)?;
    component.check("listing", (), &vec![5.0f64, 2.0])?;
    component.check("receiver", (2.0f64,), &37.0f64)?;
    assert!(component.call::<_, Vec<f64>>("invalid", ()).is_err());
    Ok(())
}

#[test]
fn recursive_json_schemas_produce_independent_checked_native_graphs() -> Result<()> {
    let mut component = Instance::compile(
        r#"
        package test:recursive-json;
        world boundary { export decode: func(text: string, iterations: u32) -> string; }
    "#,
        r#"
        interface Node { value: number; children: Node[]; next: Node | null }
        function perry_json_parse_0(n:number) {return n;}
        function perry_json_cursor_1(n:number) {return n;}
        function perry_json_decode_3(n:number) {return n;}
        function sum(node: Node) {
            let value = node.value;
            for (let i = 0; i < node.children.length; i++) value += sum(node.children[i]);
            if (node.next !== null) value += sum(node.next);
            return value;
        }
        export function decode(text: string, iterations: number): string {
            try {
                let total = 0;
                for (let i = 0; i < iterations; i++) {
                    const first: Node = JSON.parse(text);
                    const second: Node = JSON.parse(text);
                    const snapshot = JSON.parse(text);
                    const view: Node = snapshot;
                    if (sum(view) !== sum(second)) throw new Error('snapshot differs');
                    first.value += 100;
                    total = sum(first) + sum(second);
                }
                return String(perry_json_parse_0(perry_json_cursor_1(perry_json_decode_3(total))));
            } catch (error) { return error.name; }
        }
    "#,
    )?;
    let leaf = serde_json::json!({"value": 2, "children": [], "next": null});
    let tree =
        serde_json::json!({"value": 3, "children": [leaf.clone(), leaf.clone()], "next": leaf});
    component.check("decode", (&tree.to_string(), 1000u32), &"118".to_owned())?;
    let invalid = serde_json::json!({"value": 3, "children": [{"value": "wrong", "children": [], "next": null}], "next": null});
    component.check(
        "decode",
        (&invalid.to_string(), 1u32),
        &"TypeError".to_owned(),
    )?;
    Ok(())
}

#[test]
fn variant_payloads_share_numeric_storage_across_tags() -> Result<()> {
    boundary!(
        r#"package test:series;
        world boundary {
            record series { values: list<f64> }
            variant sample { empty, data(series), mirror(series) }
            variant wider { annotation(string), empty, data(series), mirror(series) }
            export parsed: func(text: string) -> sample;
            export adjust: func(input: sample, text: string) -> string;
            export extended: func(text: string) -> string;
        }"#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
        import type { Sample, Wider } from './types/world';
        export function parsed(text: string): Sample {
            return { tag: "data", val: { values: [parseInt(text)] } };
        }
        function show(s: Sample) { return s.tag === "empty" ? "-" : s.val.values.join(","); }
        export function adjust(input: Sample, text: string): string {
            const view: Wider = input;
            if (view.tag !== "data") return show(parsed(text));
            const values = view.val.values;
            values.push(parseInt(text));
            const out: Sample = { tag: "mirror", val: { values } };
            return show(out);
        }
        function wrap(text: string, values: number[]): Wider {
            return text ? { tag: "mirror", val: { values } } : { tag: "annotation", val: text };
        }
        export function extended(text: string): string {
            const values = [text.length];
            const view = wrap(text, values);
            if (view.tag === "mirror") view.val.values.push(0.5);
            return values.join(",");
        }
        "#,
    )?;
    let data = Sample::Data(Series { values: vec![3.25] });
    let wide = "9007199254740993";
    component.check("adjust", (&data, wide), &format!("3.25,{wide}"))?;
    component.check("adjust", (&Sample::Empty, wide), &wide.to_owned())?;
    component.check("extended", ("abc",), &"3,0.5".to_owned())?;
    component.check(
        "parsed",
        ("1",),
        &Sample::Data(Series { values: vec![1.0] }),
    )
}

#[test]
fn heterogeneous_variants_keep_only_the_active_payload() -> Result<()> {
    boundary!(
        r#"
        package test:variant-values;
        world boundary {
            record point { x: f64, label: string }
            variant value { empty, number(f64), text(string), alias(string), maybe(option<string>), point(point), bytes(list<u8>) }
            type fallback-value = value;
            record packet { values: list<value>, optional: option<value>, current: value }
            variant only { wide(tuple<u64, s64>) }
            export single: func(v: option<only>) -> option<only>;
            variant narrow { small(f32), word(u32) }
            variant outer { narrow(narrow), wide(f64), empty }
            export joined: func(value: outer) -> outer;
            export echo: func(values: list<value>) -> list<value>;
            export inspect: func(value: packet) -> packet;
            export choose: func(packet: packet, fallback: fallback-value, use-current: bool) -> value;
            export make: func(which: u32) -> value;
            export project: func(points: list<point>, value: value, rename: bool) -> list<value>;
            export describe: func(value: value) -> result<string>;
        }
        "#
    );
    let mut component = Instance::compile(
        WIT,
        r#"
        import type { FallbackValue, Only, Outer, Packet, Point, Value, WitInput } from './types/world';
        export function single(v: Only | null) { return v; }
        export function joined(value: Outer) { return value; }
        export function echo(values: Value[]) { return values; }
        export function inspect(value: Packet) { return value; }
        export function choose(packet: Packet, fallback: FallbackValue, useCurrent: boolean): Value {
            const selected = useCurrent ? packet.current : fallback;
            return selected;
        }
        export function make(which: number): WitInput<Value> {
            if (which === 0) return { tag: 'empty' };
            if (which === 1) return { tag: 'number', val: 42.5 };
            if (which === 2) return { tag: 'text', val: 'héllo' };
            if (which === 3) return { tag: 'point', val: { x: 7, label: 'seven' } };
            return { tag: 'bytes', val: 'byte text' };
        }
        export function project(points: Point[], value: Value, rename: boolean): Value[] {
            class Label {
                constructor(xs: any) { xs[Symbol.toStringTag] = "Coordinates"; }
            }
            function install(xs: any) { xs[Symbol.iterator] = () => [7].values(); }
            const other: any = [1];
            new Label(other);
            install(other);
            if ([...other][0] !== 7) return [];
            const visit = rename ? (xs: Point[]) => { xs[0].label = "fresh"; } : JSON.parse("null");
            if (visit) visit(points);
            const out: Value[] = [];
            for (const p of points) {
                if (value.tag !== "point") break;
                const label = value.val.label + ":" + p.label;
                out.push({ tag: "point", val: { label, x: value.val.x } });
            }
            return out;
        }
        export function describe(value: Value) {
            switch (value.tag) {
                case 'number': return String(value.val + 1);
                case 'point': return value.val.label + ':' + value.val.x;
                case 'bytes': return new TextDecoder().decode(value.val);
                default: return value.val === undefined ? 'none' : value.val === null ? 'nil' : value.val + '!';
            }
        }
        "#,
    )?;
    for value in [None, Some(Only::Wide((u64::MAX, i64::MIN)))] {
        component.check("single", (&value,), &value)?;
    }
    let values = vec![
        Value::Empty,
        Value::Number(42.5),
        Value::Text("héllo".into()),
        Value::Point(Point {
            x: 7.0,
            label: "seven".into(),
        }),
        Value::Bytes(b"byte text".to_vec()),
    ];
    for (index, (value, expected)) in values
        .iter()
        .zip(["none", "43.5", "héllo!", "seven:7", "byte text"])
        .enumerate()
    {
        component.check("make", (index as u32,), value)?;
        component.check("describe", (value,), &Ok::<_, ()>(expected.to_owned()))?;
    }
    for (value, expected) in [
        (Value::Alias("alias".into()), "alias!"),
        (Value::Maybe(Some("word".into())), "word!"),
        (Value::Maybe(None), "nil"),
    ] {
        component.check("describe", (value,), &Ok::<_, ()>(expected.to_owned()))?;
    }
    let packet = Packet {
        optional: Some(values[2].clone()),
        current: values[3].clone(),
        values,
    };
    let points = vec![Point {
        x: 2.0,
        label: "old".into(),
    }];
    for (rename, label) in [(false, "seven:old"), (true, "seven:fresh")] {
        component.check(
            "project",
            (&points, &packet.current, rename),
            &vec![Value::Point(Point {
                x: 7.0,
                label: label.into(),
            })],
        )?;
    }
    for (use_current, expected) in [(true, &packet.current), (false, &Value::Empty)] {
        component.check("choose", (&packet, &Value::Empty, use_current), expected)?;
    }
    component.check("inspect", (&packet,), &packet)?;
    component.check("echo", (&packet.values,), &packet.values)?;
    for value in [
        Outer::Narrow(Narrow::Small(-0.0)),
        Outer::Narrow(Narrow::Small(-13.25)),
        Outer::Narrow(Narrow::Word(0x8000_0001)),
        Outer::Wide(-0.0),
        Outer::Wide(-29.5),
        Outer::Empty,
    ] {
        let actual: Outer = component.call("joined", (&value,))?;
        assert_eq!(actual, value);
        match (actual, value) {
            (Outer::Narrow(Narrow::Small(actual)), Outer::Narrow(Narrow::Small(expected))) => {
                assert_eq!(actual.to_bits(), expected.to_bits());
            }
            (Outer::Wide(actual), Outer::Wide(expected)) => {
                assert_eq!(actual.to_bits(), expected.to_bits());
            }
            _ => {}
        }
    }
    Ok(())
}

#[test]
fn base64_round_trips_wit_byte_lists() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:base64; world boundary {export round-trip:func(input:list<u8>)->list<u8>; export prefix:func()->u32;}",
        "export function roundTrip(input) {
            return Uint8Array.fromBase64(input.toBase64());
        }
        export function prefix() {
            const dest = new Uint8Array(3);
            const {read, written} = dest.setFromBase64('YWJj!');
            if (written !== 3 || dest.toBase64() !== 'YWJj') throw new Error('short decode');
            return read;
        }",
    )?;
    for input in [vec![], vec![0xff], vec![0, 0x80], (0..=255u8).collect()] {
        guest.check("round-trip", (&input,), &input)?;
    }
    guest.check("prefix", (), &4u32)
}

#[test]
fn canonical_byte_payloads_reuse_input_storage_in_both_directions() -> Result<()> {
    let mut resolve = wit_parser::Resolve::default();
    let package = resolve.push_str("reuse.wit", "package test:reuse; world reuse {export text:func(value:string)->list<u8>;export bytes:func(value:list<u8>)->list<u8>;}")?;
    let world = resolve.select_world(&[package], Some("reuse"))?;
    let compiled = compile_for_world(
        "export function text(value:string) {return value;} export function bytes(value:Uint8Array) {if(value.length>0)value[0]=65;return value;}",
        "reuse.ts",
        &resolve,
        world,
        false,
    )?;
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, compiled.core)?;
    let mut store = Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[])?;
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    let allocate =
        instance.get_typed_func::<(i32, i32, i32, i32), i32>(&mut store, "cabi_realloc")?;
    for name in ["text", "bytes"] {
        let run = instance.get_typed_func::<(i32, i32), i32>(&mut store, name)?;
        let post = instance.get_typed_func::<i32, ()>(&mut store, &format!("cabi_post_{name}"))?;
        for text in ["ASCII", "Grüße 漢字😀"] {
            let input = allocate.call(&mut store, (0, 0, 1, text.len() as i32))?;
            memory.write(&mut store, input as usize, text.as_bytes())?;
            let output = run.call(&mut store, (input, text.len() as i32))? as usize;
            let data = memory.data(&store);
            let returned =
                u32::from_le_bytes(data[output..output + 4].try_into().unwrap()) as usize;
            let len = u32::from_le_bytes(data[output + 4..output + 8].try_into().unwrap()) as usize;
            assert_eq!(
                returned, input as usize,
                "{name} made an extra guest payload copy"
            );
            assert_eq!(len, text.len());
            let mut expected = text.as_bytes().to_vec();
            if name == "bytes" {
                expected[0] = b'A';
            }
            assert_eq!(&data[returned..returned + len], expected);
            post.call(&mut store, output as i32)?;
        }
    }
    Ok(())
}

#[test]
fn generic_pages_and_results_use_concrete_wit_records() -> Result<()> {
    boundary!(
        r#"package test:generics;
world boundary {
  record page { next: option<string>, data: list<f64> }
  export echo: func(value: page) -> result<page, string>;
  export parsed: func() -> result<page>;
  export stringify: func(value: page) -> result<string>;
}"#
    );
    let source = r#"
interface Page<T> {data:T[];next:string|null}
type Result<T>={ok:true;value:T}|{ok:false;error:string};
export function echo(value:Page<number>):Result<Page<number>> {return {ok:true,value};}
export function parsed():Page<number> {return JSON.parse('{"extra":true,"data":[1,2],"next":null}');}
export function stringify(value:Page<number>) {return JSON.stringify(value);}
"#;
    let mut instance = Instance::compile(WIT, source)?;
    let page = Page {
        data: vec![1.0, 2.0],
        next: None,
    };
    assert_eq!(
        instance.call::<_, Result<Page, ()>>("parsed", ())?.as_ref(),
        Ok(&page)
    );
    assert_eq!(
        instance
            .call::<_, Result<Page, String>>("echo", (&page,))?
            .as_ref(),
        Ok(&page)
    );
    instance.check(
        "stringify",
        (&page,),
        &Ok::<_, ()>("{\"next\":null,\"data\":[1,2]}".to_owned()),
    )?;
    Ok(())
}

#[test]
fn static_modules_resolve_aliases_namespaces_and_reexports() -> Result<()> {
    let directory = tempfile::tempdir()?;
    std::fs::write(
        directory.path().join("left.ts"),
        "export function value(x: number): number { const values = new Map<string, number>(); values.set('x', x); return values.get('x') + 1; }",
    )?;
    std::fs::write(
        directory.path().join("right.ts"),
        "export function value(x: number): number { const values = new Set<number>([x]); return values.size * x * 2; }",
    )?;
    // A default import binds the default export, of a built-in module too, as a value.
    std::fs::write(
        directory.path().join("base.ts"),
        "export const scale = 1000; export default { scale: 10 };",
    )?;
    let entry = directory.path().join("main.ts");
    let entry = entry.to_string_lossy();
    let source = "import { value as left } from './left'; import * as right from './right.js'; \
                  import base from './base'; import path from 'node:path'; \
                  export function run(x: number) { const posix = path; return right.value(left(x)) + base.scale + posix.join('a', '..', 'bc').length; } \
                  export { value as reexported } from './left.js';";
    let mut program =
        crate::core_program::Program::from_wasm(perry_wit::compile_core(source, &entry)?);
    for marker in ["perry_constructor:", "$$perry", "arrayRecord"] {
        assert!(
            !program
                .wasm
                .windows(marker.len())
                .any(|bytes| bytes == marker.as_bytes())
        );
    }
    assert_eq!(program.number("run", 5.0), 24.0);
    assert_eq!(program.number("reexported", 5.0), 6.0);
    Ok(())
}

/// Each name the SDK declares for a built-in module binds to an export of the compiled module.
#[test]
fn built_in_modules_export_every_sdk_declaration() -> Result<()> {
    use anyhow::Context;
    let declarations = include_str!("../../../crates/perry-input/src/sdk/runtime.d.ts");
    let mut checked = 0;
    for block in declarations.split("declare module \"").skip(1) {
        let Some((specifier, body)) = block.split_once("\" {") else {
            continue;
        };
        if !matches!(
            specifier,
            "node:buffer" | "node:path" | "node:querystring" | "node:string_decoder"
        ) {
            continue;
        }
        let names: std::collections::BTreeSet<&str> = body
            .lines()
            .filter_map(|line| {
                let declaration = line.trim().strip_prefix("export ")?;
                let (kind, rest) = declaration.split_once(' ')?;
                (kind != "default")
                    .then(|| {
                        rest.split(|c: char| !c.is_alphanumeric() && c != '_')
                            .next()
                    })
                    .flatten()
            })
            .collect();
        let names = names.into_iter().collect::<Vec<_>>().join(", ");
        let source = format!(
            "import type {{ {names} }} from '{specifier}'; export function run(x: number): number {{ return x; }}"
        );
        perry_wit::compile_core(&source, "main.ts")
            .with_context(|| format!("{specifier} exports {names}"))?;
        checked += 1;
    }
    assert_eq!(checked, 4);
    Ok(())
}

/// As in Node, `import type` does not evaluate its module, an import with only inline `type`
/// specifiers does, and a class of a module never evaluated is rejected as a type.
#[test]
fn static_modules_evaluate_only_for_value_imports() -> Result<()> {
    let directory = tempfile::tempdir()?;
    std::fs::write(
        directory.path().join("log.ts"),
        "export const log: string[] = [];",
    )?;
    std::fs::write(
        directory.path().join("side.ts"),
        "import { log } from './log'; log.push('side'); \
         export interface Shape { y: number } export class Box { x = 1; } \
         type Unused = Box; export interface Held { box: Box }",
    )?;
    let entry = directory.path().join("main.ts");
    let entry = entry.to_string_lossy();
    let run = "import { log } from './log'; \
               export function run(x: number): number { const shape: Shape = { y: x }; return log.length * 10 + shape.y; }";
    for (imports, expected) in [
        ("import type { Shape } from './side';", 5.0),
        ("import { type Shape } from './side';", 15.0),
    ] {
        let source = format!("{imports} {run}");
        let mut program =
            crate::core_program::Program::from_wasm(perry_wit::compile_core(&source, &entry)?);
        assert_eq!(program.number("run", 5.0), expected, "{imports}");
    }
    // A class counts only in types that the program reaches, here directly and through `Held`;
    // the unused alias `Unused` does not.
    for imported in ["Box", "Held"] {
        let class_type = format!(
            "import type {{ {imported} }} from './side'; \
             export function run(x: number): number {{ const value: {imported} | undefined = undefined; return x; }}"
        );
        assert!(matches!(
            perry_wit::compile_core(&class_type, &entry),
            Err(error) if error.to_string().contains("Class 'Box' is used as a type")
        ));
    }
    Ok(())
}

#[test]
fn static_modules_preserve_pattern_bindings_and_property_keys() -> Result<()> {
    let declarations = r#"
        function peek() { return calls; }
        let message = '';
        try { peek(); } catch (error) { message = error.message; }
        let calls = 0;
        function mark(n: number): number { calls += 1; return n; }
        let items: (number | undefined)[] = [undefined, 2, , 4];
        function reset(): number { items = [9]; return mark(1); }
        const [first = reset(), , ...rest] = items;
        const [...copy] = items;
        copy[0] = 7;
        interface Row { zero: number; absent?: number; nest: { key: number } }
        const row: Row = { zero: 0, nest: { key: 4 } };
        const {zero = mark(9), absent = mark(8), nest: {key: renamed}} = row;
        function score(first: number): number {
            if (message !== "Cannot access 'calls' before initialization") return -2;
            if (!(0 in rest) || rest[0] !== undefined || rest[1] !== 4 || items[0] !== 9) return -1;
            return calls * 1000 + zero * 100 + absent * 10 + renamed + first + rest.length;
        }
    "#;
    let run = "export function run(__perry_module_0_first: number): number { const __perry_module_1_answer = __perry_module_0_first; return score(__perry_module_1_answer) + first; }";
    let directory = tempfile::tempdir()?;
    let path = directory.path().join("main.ts");
    let path = path.to_string_lossy();
    std::fs::write(
        directory.path().join("helper.ts"),
        format!("{declarations} export const [answer] = [first]; export {{ score as compute }};"),
    )?;
    for source in [
        format!("{declarations} {run}"),
        format!("export {{}}; {declarations} {run}"),
        "import {answer as first, compute as score} from './helper'; ".to_owned() + run,
    ] {
        let mut program =
            crate::core_program::Program::from_wasm(perry_wit::compile_core(&source, &path)?);
        assert_eq!(program.number("run", 3.0), 2090.0);
    }
    Ok(())
}

/// A world importing `wasi:clocks/timezone` reads the clock once per call and applies the
/// host's offset at that instant, with `none` as UTC and the host's own `iana-id` accepted.
#[test]
fn temporal_now_uses_the_offset_at_the_sampled_instant() -> Result<()> {
    use wasmtime_wasi::p3::bindings::clocks::system_clock::Instant;
    #[derive(Default)]
    struct Clock {
        seconds: i64,
        nanoseconds: u32,
        offset: Option<i64>,
        reads: u32,
        lookups: u32,
    }
    let bytes = Standard.component(
        "package test:time; world app {
            import wasi:clocks/system-clock@0.3.0;
            import wasi:clocks/timezone@0.3.0;
            export local-date: func() -> string;
            export local-time: func(zone: option<string>) -> string;
            export instant: func() -> string;
            export zone-id: func() -> string;
        }",
        "app",
        "now.ts",
        "export function localDate() { return Temporal.Now.plainDateISO().toString(); }
         export function localTime(zone: string | null) {
             try { return Temporal.Now.plainDateTimeISO(zone ?? undefined).toString(); }
             catch (e) { return e.name; }
         }
         export function instant() { return Temporal.Now.instant().toString(); }
         export function zoneId() { return Temporal.Now.timeZoneId(); }",
    )?;
    let engine = Engine::default();
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::<Clock>::new(&engine);
    linker
        .instance("wasi:clocks/system-clock@0.3.0")?
        .func_wrap("now", |mut store, ()| {
            let clock = store.data_mut();
            clock.reads += 1;
            Ok((Instant {
                seconds: clock.seconds,
                nanoseconds: clock.nanoseconds,
            },))
        })?;
    let mut timezone = linker.instance("wasi:clocks/timezone@0.3.0")?;
    timezone.func_wrap("utc-offset", |mut store, (at,): (Instant,)| {
        let clock = store.data_mut();
        assert_eq!(
            (at.seconds, at.nanoseconds),
            (clock.seconds, clock.nanoseconds)
        );
        clock.lookups += 1;
        Ok((clock.offset,))
    })?;
    timezone.func_wrap("iana-id", |store, ()| {
        Ok((store.data().offset.map(|_| "America/New_York".to_owned()),))
    })?;
    let mut store = Store::new(&engine, Clock::default());
    let instance = linker.instantiate(&mut store, &component)?;
    let date = instance.get_typed_func::<(), (String,)>(&mut store, "local-date")?;
    let time = instance.get_typed_func::<(Option<&str>,), (String,)>(&mut store, "local-time")?;
    let instant = instance.get_typed_func::<(), (String,)>(&mut store, "instant")?;
    let zone = instance.get_typed_func::<(), (String,)>(&mut store, "zone-id")?;
    for (seconds, nanos, offset, local) in [
        (
            1_768_451_400,
            123_456_789,
            Some(-18_000_000_000_000),
            "2026-01-14T23:30:00.123456789",
        ),
        (
            1_784_089_800,
            0,
            Some(-14_400_000_000_000),
            "2026-07-15T00:30:00",
        ),
        (0, 1, Some(-2), "1969-12-31T23:59:59.999999999"),
        (-1, 999_999_999, None, "1969-12-31T23:59:59.999999999"),
    ] {
        *store.data_mut() = Clock {
            seconds,
            nanoseconds: nanos,
            offset,
            ..Clock::default()
        };
        assert_eq!(Some(date.call(&mut store, ())?.0.as_str()), local.get(..10));
        assert_eq!(time.call(&mut store, (None,))?.0, local);
        let expected_id = if offset.is_some() {
            "America/New_York"
        } else {
            "UTC"
        };
        assert_eq!(zone.call(&mut store, ())?.0, expected_id);
        assert_eq!((store.data().reads, store.data().lookups), (2, 2));
    }
    assert_eq!(
        instant.call(&mut store, ())?.0,
        "1969-12-31T23:59:59.999999999Z"
    );
    assert_eq!(
        time.call(&mut store, (Some("+05:30"),))?.0,
        "1970-01-01T05:29:59.999999999"
    );
    for invalid in ["Europe/Vienna", "+24:00", "+00:00:30", "", "Z"] {
        assert_eq!(time.call(&mut store, (Some(invalid),))?.0, "RangeError");
    }
    assert_eq!((store.data().reads, store.data().lookups), (4, 2));
    store.data_mut().offset = Some(-18_000_000_000_000);
    assert_eq!(
        time.call(&mut store, (Some("America/New_York"),))?.0,
        "1969-12-31T18:59:59.999999999"
    );
    // WASI bounds `utc-offset` below one day; a larger answer throws instead of shifting dates.
    store.data_mut().offset = Some(86_400_000_000_000);
    assert_eq!(time.call(&mut store, (None,))?.0, "RangeError");
    Ok(())
}

#[test]
fn writes_through_mixed_array_arguments_reach_the_original_allocation() -> Result<()> {
    let mut guest = Instance::compile(
        "package test:alias; world boundary {
            export direct: func() -> f64; export via-ctor: func() -> f64;
            export choose: func(first: bool) -> f64;
        }",
        r#"
        function set(items) { items[0] = 4; }
        class Box { items; constructor(items) { this.items = items; } }
        export function direct() {
            const xs = [1, 'x'], empty = [];
            set(xs.length ? xs : empty);
            return xs[0];
        }
        export function viaCtor() {
            const xs: [number, string] = [1, 'x'];
            const alias: [number, string] = xs;
            const ys: [number, string] = [2, 'y'];
            const box = new Box(alias);
            const other = new Box(ys);
            new Box([]);
            box.items[0] = 4;
            other.items.push(5);
            return ys.length === 3 && xs.length === 2 ? xs[0] : 0;
        }
        function grow(first: boolean, items: (string | number)[]) {
            const xs: [number, string] = [1, 'x'];
            const selected = first ? xs : items;
            selected.push(3);
            return xs.length * 10 + items.length;
        }
        export function choose(first: boolean) {
            return grow(first, [2]);
        }"#,
    )?;
    guest.check("direct", (), &4.0f64)?;
    guest.check("via-ctor", (), &4.0f64)?;
    guest.check("choose", (true,), &31.0f64)?;
    guest.check("choose", (false,), &22.0f64)
}
