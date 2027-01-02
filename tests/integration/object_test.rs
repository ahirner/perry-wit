use crate::node_oracle::assert_numbers;

#[test]
fn property_reads_preserve_identity_effects_and_absence() -> anyhow::Result<()> {
    let lookup = include_str!("../fixtures/observations/lookup.js");
    let storage = include_str!("../fixtures/observations/storage.js");
    let tools = include_str!("../fixtures/observations/tools.js");
    for (name, source, expected) in [
        ("lookup.js", lookup, 9.),
        ("storage.js", storage, 23.),
        ("tools.js", tools, 5.),
    ] {
        // The raw Core export must have a numeric ABI even when run() reads a dynamic field.
        let probe = format!(
            "{source}\nexport function probe() {{ const value = run(); return typeof value === 'number' ? +value : NaN }}"
        );
        crate::node_oracle::assert_exports(name, &probe, &[("probe", &[], expected)])?;
    }
    assert_numbers(
        r#"
        function position(match: any) { return match.index; }
        export function run(found: number) {
            try { return +position(/b/.exec(found ? "ab" : "a")); }
            catch (e) { return e instanceof TypeError ? -1 : -2; }
        }
        function read(this: Counter) { return this.count }
        class Counter {
            count = 0
            get next() { this.count++; return read }
        }
        export function calls() {
            const cell = new Counter()
            return 10 * cell.next() + cell.next.call(cell)
        }
        "#,
        &[("run", &[1.], 1.), ("run", &[0.], -1.), ("calls", &[], 12.)],
    )?;
    for source in [
        include_str!("../fixtures/observations/iterator.ts"),
        include_str!("../fixtures/observations/reentry.ts"),
    ] {
        assert_numbers(
            source,
            &[("run", &[1.], 1.), ("run", &[0.], 7.), ("run", &[-1.], 7.)],
        )?;
    }
    assert_numbers(
        r#"
        export function indirect(): number {
            const items = [1];
            const row: any = { value: { x: 1 } };
            function install(xs: any, target: any) {
                target.value = 6;
                xs[Symbol.iterator] = () => [7].values();
            }
            const callbacks: any = new WeakMap();
            const key = {};
            callbacks.set(key, install);
            callbacks.get(key)(items, row);
            if (row.value !== 6) return -2;
            for (const n of items) return n;
            return -1;
        }
        export function inherited(): number {
            const cell = { n: 1 };
            const leaf: any = Object.create(Object.create({ cell }));
            leaf.cell.n = "text";
            return typeof cell.n === "string" ? 5 : 6;
        }
        "#,
        &[("indirect", &[], 7.), ("inherited", &[], 5.)],
    )?;
    assert_numbers(
        include_str!("../fixtures/observations/edits.ts"),
        &[
            ("inheritedGetter", &[], 2.),
            ("sharedLayout", &[], 53.),
            ("emptyLiteral", &[], 2.),
            ("hole", &[], 3.),
            ("computedKey", &[1.], 4.),
            ("computedKey", &[0.], 1.),
            ("throughCallback", &[0.], 181.),
            ("throughCallback", &[1.], 828.),
            ("untypedCallee", &[0.], -1.),
            ("untypedCallee", &[1.], 2.),
            ("untypedCallee", &[2.], -1.),
            ("untypedCallee", &[3.], 4.),
            ("laterJob", &[], 2.),
            ("parsedMembers", &[], 3.),
            ("builtinSubclass", &[], 519.),
        ],
    )
}

#[test]
fn later_code_leaves_the_methods_of_a_list_in_place() -> anyhow::Result<()> {
    assert_numbers(
        r#"
const numbers = [1], texts = ["a"];
const adds = (value: any) => typeof value.push === "function";
const found = adds(numbers);
const lists = [numbers, texts];
export function run(): number { return found ? lists.length : -1; }
"#,
        &[("run", &[], 2.)],
    )
}

#[test]
fn calling_a_method_that_a_value_lacks_throws() -> anyhow::Result<()> {
    for value in [
        "[n]",
        "[n, 'a']",
        "n",
        "`${n}`",
        "/a/",
        "new Date(n)",
        "new Map([[n, n]])",
    ] {
        let source = format!(
            r#"
export function run(n: number): number {{
    const value = {value};
    try {{ return (value as any).missing(() => 1); }}
    catch (error) {{ return error instanceof TypeError ? n : -1; }}
}}
"#
        );
        assert_numbers(&source, &[("run", &[1.], 1.)])?;
    }
    Ok(())
}

#[test]
fn recursive_union_stabilizes_a_fold_accumulator() -> anyhow::Result<()> {
    assert_numbers(
        r#"
type Tree = { kind: 'leaf', value: number } | { kind: 'pair', left: Tree, right: Tree };
function fold(xs: Tree[]): Tree {
    return xs.reduce((left, right) => ({ kind: 'pair', left, right }));
}
export function run(n: number): number {
    const leaf: Tree = { kind: 'leaf', value: n };
    const t = fold([leaf, leaf, leaf]);
    if (t.kind !== 'pair' || t.left.kind !== 'pair' || t.right.kind !== 'leaf') return -1;
    return t.right.value;
}
"#,
        &[("run", &[7.0], 7.0)],
    )
}

#[test]
fn structural_union_keeps_discriminant_and_payload() -> anyhow::Result<()> {
    assert_numbers(
        r#"
type Token<T> = { kind: 'word', text: T } | { kind: 'end', offset: number };
function scan(n: number): Token<string> {
    if (n === 0) return { kind: 'word', text: 'a' };
    const arm: { kind: 'end', offset: number } = { kind: 'end', offset: 0 };
    const tokens: Token<string>[] = [arm];
    arm.offset = n;
    return tokens[0];
}
export function run(n: number) {
    const token = scan(n);
    return token.kind === 'word' ? token.text.length : token.offset;
}
export function width(n: number) {
    const value: string | { length: string } = n ? "abc" : { length: "x" };
    const size = value.length;
    return typeof size === "string" ? size.length : size;
}
"#,
        &[
            ("run", &[0.0], 1.0),
            ("run", &[5.0], 5.0),
            ("width", &[0.0], 1.0),
            ("width", &[1.0], 3.0),
        ],
    )
}

#[test]
fn code_can_change_a_record_that_has_a_tag_and_a_value() -> anyhow::Result<()> {
    for (change, expected) in [
        ("if (item.tag === 'n') item.val = 7", 7.),
        ("delete item.val", -1.),
        ("Object.assign(item, { val: 7 })", 7.),
        (
            "const held: Item | number[] = n ? item : [n]; if ('tag' in held && held.tag === 'n') held.val = 7",
            7.,
        ),
    ] {
        let source = format!(
            r#"
type Item = {{ tag: 'n', val?: number }} | {{ tag: 's', val?: string }};
export function run(n: number): number {{
    const item: Item = n ? {{ tag: 'n', val: n }} : {{ tag: 's', val: 'q' }};
    {change};
    return item.val === undefined ? -1 : +item.val;
}}
"#
        );
        assert_numbers(&source, &[("run", &[1.], expected)])?;
    }
    assert_numbers(
        r#"
type Item = { tag: 'n', val: number } | { tag: 'p', val: { x: number } };
const point = { x: 2 };
function move(item: Item) {
    const held = item.val;
    if (typeof held === 'object') held.x++;
}
export function run(n: number): number {
    move({ tag: 'n', val: n });
    move({ tag: 'p', val: point });
    return point.x;
}
"#,
        &[("run", &[1.], 3.)],
    )?;
    assert_numbers(
        r#"
const grown = { size: 1 };
(grown as { label?: string }).label = "late";
const named = { label: 5, size: 2 };
export function run(n: number): number {
    const held = n ? grown : named;
    named.label = 6;
    return held === grown && (held as { label?: unknown }).label === "late" ? 0 : (held as typeof named).label;
}
"#,
        &[("run", &[1.], 0.), ("run", &[0.], 6.)],
    )?;
    assert_numbers(
        r#"
const base = { a: 1 };
export function run(n: number): number {
    const item: { slot: number | { a: number, b: string } } = { slot: n };
    item.slot = { ...base, b: "xyz" };
    return typeof item.slot === "number" ? -1 : item.slot.a + item.slot.b.length;
}
"#,
        &[("run", &[7.], 4.)],
    )?;
    assert_numbers(
        r#"
const held: { b?: unknown, c: number } = { b: 1, c: 1 };
const rows = [{ c: 0 }, held];
export function run(n: number): number {
    held.b = JSON.parse("[1]")[n];
    return Object.keys(rows[1]).length;
}
"#,
        &[("run", &[0.], 2.), ("run", &[3.], 2.)],
    )?;
    assert_numbers(
        r#"
const pick = (first: boolean, a: any, b: any) => first ? a : b;
const grown: any = { c: 2.5 };
const grow = () => { grown.a = grown; };
grow();
export function run(first: number): number {
    const { a = 1 } = pick(first === 1, grown, { a: 5 });
    return a === grown ? 7 : a;
}
"#,
        &[("run", &[0.], 5.), ("run", &[1.], 7.)],
    )?;
    assert_numbers(
        r#"
const inner = { b: 7, c: undefined };
const rows = [inner, { c: inner }];
export function run(n: number): number {
    const read = inner.c;
    return read === undefined ? rows.length + n : 0;
}
"#,
        &[("run", &[1.], 3.)],
    )?;
    assert_numbers(
        r#"
const label = { a: 1, c: "m" };
const holder = { a: label, c: "m" };
const count = (...values: (boolean | string)[]) => values.filter((v) => v === "m").length;
export function run(n: number): number {
    const found = count(n > 0, label.c);
    (holder as any).a = { c: n };
    return found + (holder.a.c as any as number);
}
"#,
        &[("run", &[2.5], 3.5)],
    )
}

#[test]
fn mixed_equality_coerces_only_present_values_of_different_kinds() -> anyhow::Result<()> {
    let source = r#"
export function run(x: number) {
    const text = x ? '0' : '';
    if (text != 0 || (text == '0') !== (x !== 0)) return 1;
    if ((x == true) !== (x === 1) || false == NaN || true === 1) return 2;
    const n: number | null = x ? 0 : null;
    const b: boolean | undefined = x ? false : undefined;
    if (n != b || n === b || (n == false) !== (x !== 0)) return 3;
    if (9007199254740993n == 9007199254740992 || 9007199254740993n != "9007199254740993") return 4;
    function item(x: number): bigint | string { return x ? BigInt("9007199254740993") : "0"; }
    if (item(x) !== item(x)) return 6;
    const raw = JSON.parse(x ? '"4"' : '3');
    if ((raw % 2 == 0) !== (x === 1) || raw + "2" != (x ? 42 : 32)) return 5;
    return 0;
}
"#;
    assert_numbers(source, &[("run", &[0.], 0.), ("run", &[1.], 0.)])
}

#[test]
fn loose_equality_observes_conversions_after_both_operands() -> anyhow::Result<()> {
    let source = r#"
export function run(x: number) {
    let trace = "";
    const s = Symbol("n");
    function left() {
        trace += "l";
        return { [Symbol.toPrimitive](hint: string) { trace += hint; return x ? s : "1"; } };
    }
    function right() { trace += "r"; return x ? s : true; }
    if (left() != right() || trace !== "lrdefault") return 1;
    const a = left();
    if (a == null || a != a || a == {} || trace !== "lrdefaultl") return 2;
    if (s == 0 || 1n == s || { valueOf: () => null } == false) return 3;
    if (s.valueOf() !== s || Object(s).valueOf() !== s || s == Symbol("n")) return 4;
    if (Object(s)[Symbol.toPrimitive]("number") !== s || Object(s) != s) return 9;
    const value = { valueOf: () => "1", toString: () => "0" };
    if (value + "" !== "1" || value + 0 !== "10") return 5;
    try { if ({ valueOf() { throw a; } } == 1) return 6; }
    catch (e) { return e === a ? 0 : 7; }
    return 8;
}
"#;
    assert_numbers(source, &[("run", &[0.], 0.), ("run", &[1.], 0.)])
}

#[test]
fn exports_observe_changes_that_other_exports_made() -> anyhow::Result<()> {
    assert_numbers(
        r#"
const field: any = {};
const parent: any = {};
const inherited: any = Object.create(parent);
const accessor: any = {};
const prototyped: any = {};
const published: any = { y: 2 };
published.extra = 10;
const joined = [1, 2];
const looped = [1, 2];
const text = { v: 1 };
const target = { n: 5 };
const weak = new WeakRef(target);
const given: any = {};
class Reader { value: number; constructor() { this.value = field.extra ?? 0; } }
const sized = new Uint8Array(2);
const functions: any = { give: () => given, size: () => sized, see: () => field.extra ?? 0, Reader };
const called = (name: string): any => functions[[name, ""].join("")];
function fix(object: any) { object.extra = 7; }
export function indirect(): number { return called("see")() + new (called("Reader"))().value; }
export function read(): number {
    let sum = 0;
    for (const item of looped) sum += item;
    return (field.extra ?? 0) + (inherited.extra ?? 0) + (accessor.extra ?? 0)
        + (prototyped.extra ?? 0) + (published.extra ?? 0) + (given.extra ?? 0) + sum + joined.join().length
        + JSON.stringify(text).length + weak.deref()!.n + sized.length;
}
export function change(): number {
    field.extra = 100;
    parent.extra = 200;
    Object.defineProperty(accessor, "extra", { get() { return 300; } });
    Object.setPrototypeOf(prototyped, { extra: 400 });
    Object.setPrototypeOf(joined, { join: () => "joined" });
    fix(called("give")());
    Object.defineProperty(called("size")(), "length", { value: 90 });
    (looped as any)[Symbol.iterator] = function* () { yield 500; };
    (text as any).toJSON = () => "abc";
    (weak as any).deref = () => ({ n: 6 });
    return 0;
}
"#,
        &[
            ("read", &[], 30.0),
            ("indirect", &[], 0.0),
            ("change", &[], 0.0),
            ("read", &[], 1624.0),
            ("indirect", &[], 200.0),
        ],
    )?;
    assert_numbers(
        r#"
const bytes: any = new Uint8Array([1, 2]);
const functions: any = { give: () => bytes };
const kept: any = {};
export function keep(): number { kept.it = functions[["give", ""].join("")](); return 0; }
export function change(): number { Object.setPrototypeOf(kept.it, null); return 0; }
export function read(): number { return bytes instanceof Uint8Array ? bytes.length : 7; }
"#,
        &[
            ("read", &[], 2.0),
            ("keep", &[], 0.0),
            ("change", &[], 0.0),
            ("read", &[], 7.0),
        ],
    )?;
    assert_numbers(
        r#"
const bytes: any = new Uint8Array([1]);
export function change(): number { Object.setPrototypeOf(bytes, null); return 0; }
export function read(): number { return bytes instanceof Uint8Array ? 1 : 2; }
"#,
        &[("read", &[], 1.0), ("change", &[], 0.0), ("read", &[], 2.0)],
    )?;
    assert_numbers(
        r#"
const hooks: any = { redefine(x: any, k: any) { Object.defineProperty(x, k, { get() { return 1; } }); } };
const count = (rows: string[][]): number => rows.length;
export function run(k: number): number {
    const reconfigure: any = JSON.parse("[]")[0];
    if (reconfigure) reconfigure(count, hooks);
    const rows: Record<number, string[][]> = {};
    const nested: Record<number, Record<number, string[][]>> = { 0: {} };
    rows[k] = [];
    rows[k]!.push(["x"]);
    nested[0]![k] = [];
    nested[0]![k]!.push(["y"], ["z"]);
    return rows[k]!.length * 10 + nested[0]![k]!.length + (k > 9 ? count(rows[k]!) + count(nested[0]![k]!) : 0);
}
"#,
        &[("run", &[3.0], 12.0)],
    )
}

#[test]
fn indexed_functions_preserve_truth_and_identity() -> anyhow::Result<()> {
    assert_numbers(
        r#"
        export function inherited() {
            const f = (x: number) => x;
            const key = (name: string): string => JSON.parse(JSON.stringify(name));
            const value = f as any;
            return typeof value[key("call")] === "function" && value[key("length")] === 1 ? 1 : -1;
        }"#,
        &[("inherited", &[], 1.)],
    )?;
    assert_numbers(
        r#"
export function run() {
    const values = [() => 7];
    let i = 0;
    function next() { return !!values[i++]; }
    if (!next() || next() || i !== 2) return 1;
    if (typeof values[0] !== "function" || typeof values[1] !== "undefined") return 2;
    if (Object.is([() => 7][0], 0)) return 3;
    const f = () => 1;
    const aliases = [f, f];
    function make() { return () => 1; }
    const fresh = [make(), make()];
    if (!Object.is(aliases[0], aliases[1]) || Object.is(fresh[0], fresh[1])) return 4;
    var compare = (left: number, right: number) => left - right;
    return [2, 1].sort(compare)[0] === 1 ? 0 : 5;
}
"#,
        &[("run", &[], 0.0)],
    )?;
    assert_numbers(
        r#"
const steps = new Map([[2, () => 1]]);
export function run(): number {
    let sum = 0;
    for (const [key, step] of steps) sum += key * step();
    steps.forEach((step) => { sum += step(); });
    let [first, second] = [() => 10, () => 100];
    [first, second] = [second, first];
    return sum + first() - second();
}
"#,
        &[("run", &[], 93.0)],
    )?;
    assert_numbers(
        r#"
export function run(): number {
    const mixed = [...JSON.parse("[1]"), () => 3, { step: () => 4 }];
    return mixed[0] + mixed[1]() + mixed[2].step();
}
"#,
        &[("run", &[], 8.0)],
    )?;
    assert_numbers(
        r#"
class Task {
    step: () => number;
    weight: number;
    constructor(step: () => number, weight: number) { this.step = step; this.weight = weight; }
}
const total = (...steps: (() => number)[]) => {
    let sum = 0;
    for (const step of steps) sum += step();
    return sum + steps.filter((step) => step() > 1).length;
};
export function run(): number {
    const task = new Task(() => 2, 5);
    task.step = () => 3;
    return task.step() * task.weight + total();
}
"#,
        &[("run", &[], 15.0)],
    )
}

#[test]
fn boxed_url_uses_its_prototype_conversion() -> anyhow::Result<()> {
    assert_numbers(
        r#"
export function run() {
    const url = new URL("https://a.example/path");
    const input = Object(url);
    url.pathname = "/changed";
    return new URL(input).href === "https://a.example/changed" ? 0 : 1;
}
"#,
        &[("run", &[], 0.0)],
    )
}

#[test]
fn reflective_writes_survive_url_conversion() -> anyhow::Result<()> {
    for body in [
        r#"
    const { assign } = Object;
    let calls = 0;
    assign(url, { toString() { calls++; return "https://b.com/"; } });
    if (new URL(url).hostname !== "b.com" || calls !== 1) return 1;
    return url.toString() === "https://b.com/" && calls === 2 ? 0 : 2;
"#,
        r#"
    const put = Object.assign.bind(Object, url);
    function copy(source: { a: number }) { put(source); }
    const source = { a: 1, [Symbol.toPrimitive]() { throw 7; } };
    copy(source);
    try { new URL(url); } catch (e) { return e === 7 ? 0 : 1; }
    return 2;
"#,
        r#"
    const put = Reflect.get(Reflect, "set");
    put(url, Symbol.toPrimitive, () => "https://b.com/");
    return new URL(url).hostname === "b.com" ? 0 : 1;
"#,
        r#"
    const put = Reflect.set;
    if (!put({}, "toString", () => "https://b.com/", url)) return 1;
    if (new URL(url).hostname !== "b.com") return 2;
    put(url, Symbol.toPrimitive, () => { throw 12; });
    try { new URL(url); } catch (e) { return e === 12 ? 0 : 3; }
    return 4;
"#,
    ] {
        let source = format!(
            r#"
export function run() {{
    const url = new URL("https://a.com/");
{body}
}}
"#
        );
        assert_numbers(&source, &[("run", &[], 0.0)])?;
    }
    Ok(())
}

#[test]
fn same_value_evaluates_once_and_preserves_optional_numbers() -> anyhow::Result<()> {
    let source = r#"
let calls = 0;
function text() { calls++; return 'value'; }
export function run(x: number) {
    calls = 0;
    const equal = Object.is(text(), text());
    if (!equal || calls !== 2) return 1;
    const a: number | undefined = x === 0 ? -0 : undefined;
    const b: number | undefined = x === 0 ? 0 : undefined;
    if (Object.is(a, b) !== (x !== 0)) return 2;
    if (Object.is(a, 0) || Object.is(0, a)) return 3;
    if (!Object.is(a, a) || !Object.is(NaN, NaN)) return 4;
    const nan: number | undefined = x === 0 ? NaN : undefined;
    const otherNan: number | undefined = x === 1 ? undefined : Number('invalid');
    if (Object.is(nan, NaN) !== (x === 0) || Object.is(NaN, nan) !== (x === 0) ||
        !Object.is(nan, otherNan)) return 5;
    const nullable: number | null = x === 0 ? -0 : null;
    if (Object.is(nullable, 0) || Object.is(0, nullable) || !Object.is(nullable, nullable) ||
        Object.is(nullable, null) !== (x !== 0) || !Object.is(null, null)) return 6;
    const keys: (number | null | undefined)[] = [NaN, undefined, null, -0];
    if (!keys.includes(NaN) || !keys.includes(undefined) || !keys.includes(null) ||
        !keys.includes(0) || keys.includes(1)) return 7;
    const map = new Map<number | null | undefined, number>([[NaN, 1], [undefined, 2], [null, 3]]);
    map.set(NaN, 4);
    if (map.size !== 3 || map.get(NaN) !== 4 || map.get(undefined) !== 2 ||
        map.get(null) !== 3 || map.has(1)) return 8;
    const set = new Set<number | null | undefined>([NaN, NaN, undefined, null]);
    if (set.size !== 3 || !set.has(NaN) || !set.has(undefined) || !set.has(null) || set.has(1)) return 9;
    return 0;
}
"#;
    assert_numbers(source, &[("run", &[0.0], 0.0), ("run", &[1.0], 0.0)])
}

#[test]
fn surplus_method_arguments_are_evaluated_in_order() -> anyhow::Result<()> {
    let source = r#"
let trace = 0;
function step(digit: number) { trace = trace * 10 + digit; return 0; }
export function run() {
    // @ts-expect-error surplus argument
    const code = 'abc'.charCodeAt(step(1), step(2));
    // @ts-expect-error surplus argument
    const text = 'abc'.toString(step(3));
    // @ts-expect-error surplus argument
    const href = new URL('https://a.example/', undefined, step(4)).toString(step(5));
    const bytes = new Uint8Array(2);
    // @ts-expect-error surplus argument
    bytes.set([7], step(6), step(7));
    // @ts-expect-error surplus arguments
    const decoded = atob(btoa("a", step(8)), step(9));
    if (decoded !== "a") return -2;
    if (code !== 97 || text !== 'abc' || href !== 'https://a.example/' || bytes[0] !== 7) return -1;
    return trace;
}
"#;
    assert_numbers(source, &[("run", &[], 123456789.0)])
}

#[test]
fn record_enumeration_preserves_instance_order_and_presence() -> anyhow::Result<()> {
    let source = r#"
interface Pair { z: number; a: number; missing?: number }
function check(value: Pair, names: string, values: string) {
    if (Object.keys(value).join(',') !== names) return 1;
    if (Object.values(value).join(',') !== values) return 2;
    const entries = Object.entries(value);
    let keys = ''; let vals = '';
    for (const entry of entries) { keys += entry[0] + ','; vals += entry[1] + ','; }
    if (keys !== names + ',' || vals !== values + ',') return 3;
    return 0;
}
export function run() {
    const first: Pair = {z: 1, a: 2}; const second: Pair = {a: 2, z: 1};
    if (check(first, 'z,a', '1,2') !== 0) return 1;
    if (check(second, 'a,z', '2,1') !== 0) return 2;
    let trace = "";
    function step(n: number) { trace += n; return n; }
    const duplicate: Pair = { z: step(1), a: step(2), z: step(3) };
    if (trace !== "123" || check(duplicate, 'z,a', '3,2') !== 0) return 28;
    const present: Pair = { missing: undefined, z: 1, a: 2 };
    if (Object.keys(present).join(',') !== 'missing,z,a' || present.missing !== undefined) return 29;
    first.missing = undefined;
    if (Object.keys(first).join(',') !== 'z,a,missing') return 3;
    delete first.missing;
    first.missing = 3;
    if (check(first, 'z,a,missing', '1,2,3') !== 0) return 4;
    const numbered = {'10': 10, z: 1, '2': 2, a: 3};
    if (Object.keys(numbered).join(',') !== '2,10,z,a') return 5;
    const large = {z: 0, y: 1, x: 2, w: 3, v: 4, u: 5, t: 6, s: 7, r: 8};
    if (Object.keys(large).join(',') !== 'z,y,x,w,v,u,t,s,r') return 6;
    const decoded = JSON.parse<{z:number,y:number,x:number,w:number,v:number,u:number,t:number,s:number,r:number}>('{"x":2,"z":0,"r":8,"y":1,"w":3,"v":4,"u":5,"t":6,"s":7}');
    if (Object.keys(decoded).join(',') !== 'x,z,r,y,w,v,u,t,s') return 8;
    if (Object.values(decoded).join(',') !== '2,0,8,1,3,4,5,6,7') return 9;
    const parsed: any = JSON.parse('{"r":{"extra":2,"x":1}}');
    const row: {x:number} = parsed.r;
    row.x = 42;
    const child = Object.create(row);
    if (child.x !== 42 || child.extra !== 2) return 19;
    Object.defineProperty(row, 'x', {value: 23});
    if (child.x !== 23 || child.extra !== 2) return 20;
    const reflected: Pair = {z: 1, a: 2};
    Object.defineProperty(reflected, 'a', {value: 5});
    Object.assign(reflected, {z: 6, missing: 4});
    const loose: any = reflected;
    if (reflected.a !== 5 || loose.a !== 5 || reflected.z !== 6 || reflected.missing !== 4) return 21;
    if (JSON.stringify(reflected) !== '{"z":6,"a":5,"missing":4}') return 22;
    const tuple = JSON.parse<[number,number]>('[1,2]');
    if (Object.keys(tuple).join(',') !== '0,1') return 16;
    const partial = JSON.parse<{a:unknown,b:unknown}>('{"b":2}');
    if (Object.keys(partial).join(',') !== 'b') return 12;
    if (JSON.stringify(Object.values(partial)) !== '[2]') return 13;
    if (JSON.stringify(Object.entries(partial)) !== '[["b",2]]') return 14;
    partial.a = 3;
    if (Object.keys(partial).join(',') !== 'b,a') return 17;
    if (JSON.stringify(Object.entries(partial)) !== '[["b",2],["a",3]]') return 18;
    const empty = JSON.parse<{only:unknown}>('{}');
    if (Object.keys(empty).length !== 0) return 15;
    const wide = {/*FIELDS*/};
    if (Object.keys(wide).join(',') !== '/*NAMES*/') return 10;
    if (Object.values(wide).join(',') !== '/*VALUES*/') return 11;
    const collision1 = {x: 1}; const collision2 = {x: 'two'}; const collision3 = {x_2: 3};
    if (collision1.x + collision2.x.length + collision3.x_2 !== 7) return 7;
    const handlers = {read: () => 23};
    const copied = {...handlers};
    if (Object.keys(copied).join(',') !== 'read' || copied.read() !== 23) return 23;
    if (JSON.stringify(Object.entries("ab")) !== '[["0","a"],["1","b"]]' || Object.values("ab").join("") !== "ab") return 24;
    let order = "";
    const entry = {
        get "0"() { order += "k"; return { toString() { order += "s"; return "id"; } }; },
        get "1"() { order += "v"; return 5; },
    };
    const rebuilt = Object.fromEntries([entry]);
    if (rebuilt.id !== 5 || order !== "kvs") return 25;
    let calls = 0;
    const key = { toString() { return calls++ === 0 ? "id" : "alias"; } };
    try { Object.getOwnPropertyDescriptor(null, key); return 26; } catch {}
    const descriptors = Object.getOwnPropertyDescriptors(rebuilt);
    const field = Object.getOwnPropertyDescriptor(rebuilt, key);
    descriptors[key] = field;
    if (calls !== 2 || Object.create(null, descriptors).alias !== 5) return 27;
    return 0;
}
"#;
    let names = (0..70)
        .rev()
        .map(|index| format!("p{index}"))
        .collect::<Vec<_>>();
    let values = (0..70)
        .rev()
        .map(|index| index.to_string())
        .collect::<Vec<_>>();
    let fields = names
        .iter()
        .zip(&values)
        .map(|(name, value)| format!("{name}:{value}"))
        .collect::<Vec<_>>();
    let source = source
        .replace("/*FIELDS*/", &fields.join(","))
        .replace("/*NAMES*/", &names.join(","))
        .replace("/*VALUES*/", &values.join(","));
    assert_numbers(&source, &[("run", &[], 0.0)])
}

#[test]
fn reusing_a_captured_descriptor_keeps_each_installed_value() -> anyhow::Result<()> {
    assert_numbers(
        r#"
const descriptor = {value: undefined, enumerable: false};
function install(target, n) {
    descriptor.value = {n};
    try { Object.defineProperty(target, "field", descriptor); }
    finally { descriptor.value = undefined; }
}
export function run(n: number): number {
    const a = {}, b = {};
    install(a, n);
    install(b, n + 1);
    return descriptor.value === undefined ? Number(a.field.n) + Number(b.field.n) : -1;
}
"#,
        &[("run", &[7.0], 15.0)],
    )
}

#[test]
fn replacing_a_returned_field_with_a_getter_preserves_other_instances() -> anyhow::Result<()> {
    assert_numbers(
        r#"
function make(n) { return {n}; }
function install(o) {
    const n = o.n;
    Object.defineProperty(o, "n", {get: () => n + 4, configurable: true});
}
export function run(n: number): number {
    const a = make(n), b = make(2 * n);
    const alias = a;
    install(alias);
    return Number(a.n) + Number(b.n);
}
"#,
        &[("run", &[7.0], 25.0)],
    )
}
