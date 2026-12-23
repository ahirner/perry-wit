//! JSON-copy normalization rewrites `JSON.parse(JSON.stringify(...))` and keeps its semantics.
use super::compile;
use crate::core_program::Program;
use anyhow::Result;
use wasmtime::Val;

#[test]
fn normalize_json_copy_rewrites_parse_stringify_and_preserves_edge_cases() -> Result<()> {
    let compiled = compile(
        r#"
interface Item { a: number; b?: number; tags: string[]; nil: null; missing: undefined }
export function run(x: number) {
    const src: Item = { a: x === 0 ? -0 : x, b: undefined, tags: ["ok"], nil: null, missing: undefined };
    const other: Item = { a: 1, tags: [], nil: null, missing: undefined };
    const text = JSON.stringify(src);
    other.a = 99;
    const copy = JSON.parse<Item>(text);
    const second = JSON.parse<Item>(JSON.stringify(copy));
    second.tags.push("second");
    if (second.nil !== null || !("nil" in second) || "missing" in second) return -3;
    const sparse: (null | undefined)[] = [null, , undefined, null];
    const dense = JSON.parse<null[]>(JSON.stringify(sparse));
    if (dense.length !== 4 || !(1 in dense) || dense[1] !== null || dense[2] !== null) return -4;
    const mutated: Item = { a: 10, tags: [], nil: null, missing: undefined };
    const mText = JSON.stringify(mutated);
    mutated.a = 20;
    const preserved = JSON.parse<Item>(mText);
    const negZeroFixed = Object.is(copy.a, 0) && !Object.is(copy.a, -0);
    const entries: Record<string, number | undefined> = { keep: x, drop: undefined };
    const dictionary = JSON.parse<Record<string, number | undefined>>(JSON.stringify(entries));
    if (Object.keys(dictionary).length !== 1 || ("drop" in dictionary) || dictionary.keep !== x) return -2;
    const rich = { x: 7, y: "hi" };
    const renamed = JSON.parse<{x:number; z?:string}>(JSON.stringify(rich));
    if (!("y" in renamed) || "z" in renamed) return -5;
    const open = JSON.parse<{x:number}>('{"x":7,"extra":{"z":1}}');
    const detached = JSON.parse<{x:number}>(JSON.stringify(open));
    (detached as any).extra.z = 5;
    if ((open as any).extra.z !== 1 || (detached as any).extra.z !== 5) return -6;
    let threw = false;
    try {
        JSON.parse<Item>(JSON.stringify({ a: NaN, tags: ["bad"], nil: null, missing: undefined }));
    } catch (e) {
        threw = e instanceof TypeError && e.message === "JSON value is not a number";
    }
    return negZeroFixed && threw && !("b" in copy) && preserved.a === 10 && second.tags.length === 2 ? copy.tags.length : -1;
}
"#,
        "func(x:f64)->s32",
    )?;
    let report = &compiled.allocation_report;
    assert!(!report.contains("parse_stringify_rewrites=0"), "{report}");
    assert!(!report.contains("parse_stringify_missed=0"), "{report}");
    let mut program = Program::from_wasm(compiled.core);
    assert_eq!(
        program.call("run", &[Val::F64(0.0f64.to_bits())]).0[0].unwrap_i32(),
        1
    );
    Ok(())
}

#[test]
fn native_copy_aligns_fields_and_materializes_array_holes() -> Result<()> {
    let compiled = compile(
        r#"
export function run(x: number) {
    const sparse: (number | undefined)[] = [1, , undefined, x];
    const source = { items: sparse, name: "items" };
    const copy = JSON.parse<{name:string; extra?:number; items:(number | null)[]}>(JSON.stringify(source));
    if (copy.name !== "items" || "extra" in copy) return -1;
    try {
        JSON.parse<{a:number}>(JSON.stringify({a: NaN}));
        return -2;
    } catch (e) {
        if (!(e instanceof TypeError) || e.message !== "JSON value does not match the declared schema") return -3;
    }
    const graph: Record<string,number> = { n: NaN };
    try {
        JSON.parse<Record<string,number>>(JSON.stringify(graph));
        return -4;
    } catch (e) {
        if (!(e instanceof TypeError) || e.message !== "JSON value is not a number") return -5;
    }
    const dense = copy.items;
    return dense.length === 4 && dense[0] === 1 && (1 in dense) && dense[1] === null && dense[2] === null && dense[3] === x ? 1 : 0;
}
"#,
        "func(x:f64)->s32",
    )?;
    let report = &compiled.allocation_report;
    assert!(!report.contains("parse_stringify_rewrites=0"), "{report}");
    assert!(report.contains("parse_stringify_missed=0"), "{report}");
    let mut program = Program::from_wasm(compiled.core);
    assert_eq!(
        program.call("run", &[Val::F64(2.0f64.to_bits())]).0[0].unwrap_i32(),
        1
    );
    Ok(())
}
