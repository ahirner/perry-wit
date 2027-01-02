use super::execute;
use anyhow::Context as _;
use anyhow::Result;

#[tokio::test(flavor = "current_thread")]
async fn lexical_capture_reads_at_invocation() -> Result<()> {
    let source = r#"
function late(n: number) {
  const read = () => t;
  let t = n;
  return read();
}
function early(n: number) {
  const read = () => t;
  const x = read();
  let t = n;
  return x;
}
function unassigned() {
  const read = () => t;
  let t;
  return read();
}
function unused(n: number) {
  let t = n;
  const unused = () => t;
  t = t + 1;
  return t;
}
function live(n: number) {
  let t = n;
  const read = () => t;
  t = t + 1;
  return read();
}
function indirectReader(n: number) {
  let t = n;
  const indirect = () => read;
  const read = () => t;
  t = t + 1;
  return indirect()();
}
console.log(late(8), late(3), unassigned(), unused(8), live(8), indirectReader(8));
try { console.log(early(8)); } catch (e) { console.log(e instanceof ReferenceError); }
"#;
    let expected = crate::node_oracle::run(source)?;
    assert_eq!(expected, "8 3 undefined 9 9 9\ntrue\n");
    let run = execute(source).await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, expected);
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn caught_writes_reach_the_thrown_object() -> Result<()> {
    let run = execute(
        r#"
const a = [1];
const other = [2];
try { throw a; } catch (e: any) { e[0] = undefined; }
console.log(a[0] === undefined, other[0]);

const record = { x: 1 };
function fail() { throw record; }
function replace(target: any, value: any) { target.x = value; }
try { fail(); } catch (e: any) { replace(e, "changed"); }
console.log(record.x);

function capture(f: () => void) {
  try { f(); } catch (e) { return { error: e }; }
}
const pair: [number, string] = [1, "a"];
const caught: any = capture(() => { throw pair; });
caught.error[0] = 5;
console.log(pair[0], caught.error === pair);
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "true 2\nchanged\n5 true\n");
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn writes_through_stored_tuple_members_reach_the_original_array() -> Result<()> {
    for (store, load) in [
        (r#"rows.push([a, "x"])"#, "rows[0][0]"),
        (r#"rows.push([a, "x"])"#, "a"),
        (r#"rows[0] = [a, "x"]"#, "rows[0][0]"),
        (
            r#"function put(r: Array<[number[], string]>, x: number[]): void { r.push([x, "x"]) }
put(rows, a)"#,
            "rows[0][0]",
        ),
    ] {
        let run = execute(&format!(
            r#"
const a: number[] = [1]
const rows: Array<[number[], string]> = []
{store}
const item = rows[0][0]
item.push(NaN)
console.log(a.length, item.length)
const b: (number | undefined)[] = {load}
b[0] = undefined
console.log(a[0], b[0], a[1])
"#
        ))
        .await?;
        assert!(run.ok, "{}", run.stderr);
        assert_eq!(
            run.stdout, "2 2\nundefined undefined NaN\n",
            "{store} → {load}"
        );
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn projected_writes_preserve_identity_across_calls_and_recursive_layouts() -> Result<()> {
    let run = execute(
        r#"
function twins(n: number) {
    const z = [n]
    return {x:z, y:z, w:[n]}
}
let buffer = []
const retained = buffer
buffer = 2
retained.push(9)
console.log(buffer, retained[0])

const oldList = [], newList = []
const holder = {list: oldList}
const previous = holder.list
holder.list = newList
previous.push(1)
holder.list.push("hello")
console.log(oldList.join(), newList.join(), previous === oldList, holder.list === newList)

const leaf = {x: 2}, parent = {child: leaf}
const siblings = []
siblings.push(leaf)
siblings.push(parent)
const path = [parent, "child", leaf]
console.log(path[0] === siblings[1], path[2] === siblings[0])

const first = twins(1), second = twins(2)
const saved: (number | undefined)[] = first.x
first.x = second.x
saved[0] = undefined
console.log(first.y[0], first.w[0], first.x[0], second.y[0])

interface Link { list: number[], next?: Link }
function walk(p: Link, n: number): number[] {
    if (n > 0 && p.next) return walk(p.next, n - 1)
    return p.list
}
const a = [1], b = [2]
const x: Link = {list:a}, y: Link = {list:b}
x.next = y
y.next = x
const selected: (number | undefined)[] = walk(x, 3)
selected[0] = undefined
console.log(a[0], b[0], selected[0])

class Base {
    list: number[] = []
    set value(v: number[]) { this.list = v }
}
class Child extends Base {}
const box = new Child(), original = [3]
box.value = original
const alias: (number | undefined)[] = box.list
alias[0] = undefined
console.log(original === alias, original[0], alias[0])

class Reuse { constructor(target: any) { return target } }
class Edit extends Reuse {
    constructor(target: any, i: number) { super(target); this[i] = undefined }
}
const values = [5, 6]
const returned: any = new Edit(values, 0)
returned[1] = "changed"
console.log(values === returned, values[0], values[1])

function applyTo(record, read) { return read(record) }
const viaClosure = [4]
let visits = 0
applyTo({list: viaClosure}, row => { visits++; return row.list })[0] = undefined
console.log(visits, viaClosure[0])

const payload = [5]
const source = {
    [Symbol.iterator]() { return this },
    next() { return { done: false, value: payload } }
}
const copy = { [Symbol.toStringTag]: "Iterator", ...source }
const delivered = copy.next().value
delivered[0] = undefined
console.log(delivered === payload, payload[0])

const viaIndex = [9]
const assign = Object.assign
const arrayLike = assign({}, {0: viaIndex, length: 1})
const row = Reflect.get(Object(Array.from(arrayLike)), "0")
row[0] = undefined
console.log(row === viaIndex, viaIndex[0])

function readEntry(pairs) { return new Map(pairs).get(1) }
const initial = [7], placed = [8], replacement = [9]
const pairs = [[1, initial]]
readEntry(pairs)[0] = undefined
const map = new Map()
const live = map.values()
map.set(1, placed)
live.next().value[0] = undefined
map.set(1, replacement)
for (const [, value] of map) value[0] = "changed"
console.log(initial[0], placed[0], replacement[0], replacement === map.get(1))

function invoke(method, receiver, args) { return Reflect.apply(method, receiver, args) }
const viaMethod = [1], viaSet = [2]
invoke(map.set, map, [2, viaMethod])
invoke(map.get, map, [2])[0] = undefined
for (const v of new Set().union(new Set([viaSet]))) v[0] = undefined
console.log(viaMethod[0], viaSet[0])

const head = [3], tail = [4]
const cursor = new Set([head, tail]).entries()
const [pair] = cursor
pair[0][0] = undefined
console.log(head[0], pair[0] === pair[1], cursor.next().value[1] === tail, cursor[0])
function readPairs(useSet) {
    const source = useSet ? new Set([1]).entries() : new Map([["k", 2]]).entries()
    for (const [k, v] of source) console.log(k, v)
}
readPairs(true)
readPairs(false)
const empty = new Set([]), full = new Set([1, 2])
let result = empty.difference(full)
console.log(result.size)
result = full.difference(empty)
console.log([...result].join())

function makeState() { return { output: [], issues: undefined } }
function finish(state) { state.issues = [1] }
const state = makeState(), other = makeState()
finish(state)
console.log(JSON.stringify(state.issues), other.issues)

interface Item { value: number | string }
function write(item: Item) { item.value = "changed" }
const item = {value: 4, extra: true}, items = [item]
const view: Item = item
write(items[0])
console.log(view === item, item.value, view.value, item.extra)
function choose(left: Item, right: Item, flag: boolean): Item { return flag ? left : right }
const left = {value: 1}, right = {value: "r"}
let currentItem: Item = left
function replace() { currentItem = right }
console.log(choose(left, right, true) === left, choose(left, right, false) === right)
replace()
console.log(currentItem === right, left.value)

function buildItem(n: number) { return {value: n, extra: true} }
function find(n: number): Item | null { return n ? buildItem(n) : null }
function lookup(n: number): Item | undefined { if (n) return buildItem(n) }
function read(n: number) {
    const x = find(n), y = lookup(n)
    console.log(x === null ? "missing" : x.value, y === undefined ? "missing" : y.value)
}
read(0)
read(4)

function seed(items) { items[0] = 1 }
function checked() { const items = []; items[0] = 1; seed(items); return items }
function mixed(value: any) {
    const items = []
    items[0] = 2
    seed(items)
    items.push(value)
    return items
}
const numbers: number[] = checked()
const object: any = JSON.parse('{"x":42}')
let current = ({item: undefined}).item
if (current === undefined) current = {first: mixed(object)[1]}
console.log(numbers[0], current.first === object)

function sameArray(values) { return values }
const separate = []
sameArray(separate)[0] = 4
function track() {
    const rows = []
    let label
    return () => {
        const first = sameArray(rows)[0]
        if (first?.label) label = first.label
        rows.push({label: "ok"})
        return label
    }
}
const readLabel = track()
console.log(separate[0], readLabel(), readLabel())

function selectList(flag, a, b) { return flag ? a : b }
function insert(flag) {
    const a = [1], b = ["a"]
    const values = selectList(flag, a, b)
    values.push(5)
    console.log(values === a, values === b, JSON.stringify([a, b]))
}
insert(true)
insert(false)

function collect(...values) {
    const saved = values
    values = null
    return saved
}
const firstGroup = collect([]), nextGroup = collect([])
firstGroup.push(7)
nextGroup.push("s")
console.log(firstGroup === nextGroup, JSON.stringify([firstGroup, nextGroup]))

function wrap(value) { return {value} }
function wrapFields(source) {
    const first = {}, second = {}
    for (const key of ["a", "b"]) {
        first[key] = wrap(source[key])
        second[key] = wrap(source[key])
    }
    return {first, second}
}
const sharedRow = {id: 7}
const wrapped = wrapFields({a: sharedRow, b: sharedRow})
const retainedField = wrapped.first.a
Object.defineProperty(retainedField, "value", {get() { return "new" }})
console.log(wrapped.first.a.value, wrapped.first.b.value === sharedRow,
  wrapped.second.a.value === sharedRow, wrapped.second.b !== wrapped.first.b)
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "2 9\n1 hello true true\ntrue true\nundefined 1 2 2\n1 undefined undefined\ntrue undefined undefined\ntrue undefined changed\n1 undefined\ntrue undefined\ntrue undefined\nundefined undefined changed true\nundefined undefined\nundefined true true undefined\n1 1\nk 2\n0\n1,2\n[1] undefined\ntrue changed changed true\ntrue true\ntrue 1\nmissing missing\n4 4\n1 true\n4 undefined ok\ntrue false [[1,5],[\"a\"]]\nfalse true [[1],[\"a\",5]]\nfalse [[[],7],[[],\"s\"]]\nnew true true true\n"
    );
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn callable_instances_preserve_arguments_identity_captures_and_exceptions() -> Result<()> {
    let run = execute(
        r#"
function failure(fn) { try { fn(); return "none"; } catch(e) { return String(e); } }
function twice(f,x) { return f(f(x)); }
function inc(n) { return n+1; }
function apply(f:(n:number)=>number, x:number):number { return f(x); }
function add(a,b) { return a+b; }
function upper(s) { return s.toUpperCase(); }
const alias=inc;
console.log(failure(()=>{throw new Error("boom");}),failure(()=>1),twice(n=>n+1,1));
console.log(alias===inc, alias===add, apply(alias,2), [1,2].map(inc).join(","));
console.log([1,2,3].reduce((acc,v)=>add(acc,v),0), [3,1,2].sort((a,b)=>add(a,-b)).join(","),
    "a-b".replace(/[a-z]/g,m=>upper(m)));
function check(condition,message) { if(!condition) throw new Error(message); }
function contract(value) {
    let checks=0;
    function verify(condition,message) { check(condition,message); checks++; }
    const again=verify;
    again(true,"ok");
    const first=failure(()=>again(value>2,"small"));
    return first+" "+checks;
}
console.log(contract(3),contract(1));
function cb(){console.log("cb");return inc;}
function mark(n:number){console.log(n);return n;}
function sum(f,x:number,...rest:number[]){return f(x)+rest[0];}
function sub(f,x:number,...rest:number[]){return f(x)-rest[0];}
class Apply { map(f, x: number) { return f(x); } }
function receiver() { console.log("receiver"); return new Apply(); }
console.log(receiver().map(cb(), mark(4), mark(9)));
function test(flag:boolean){const fn=flag?sum:sub; console.log(fn(cb(),mark(3),mark(2)));}
console.log(sum(cb(),mark(3),mark(2)));
test(true); test(false);
class Counter {
    n: number;
    constructor(n: number) { this.n = n; }
    reader() { return () => () => this.n; }
    get callback() { console.log("get"); return readArgument; }
}
function readArgument(value) { return this.n + value; }
const left = new Counter(3), right = new Counter(11);
const read = left.reader()(), other = { n: 99, read };
console.log(left["callback"](mark(2)));
left.n = 5;
console.log(other.read(), right.reader()()(), read === left.reader()());
function count(a?: number, b: number = arguments.length) { return b; }
class Args {
    n = 1;
    count(a?: number, b: number = arguments.length) { return this.n + b; }
}
const args = new Args();
console.log(count(), count(undefined), count(1, undefined), count(1, 9));
console.log(args.count(), args.count(1, undefined));
function outer(n: number) {
    function inner(a?: number, b: number = arguments.length) { return n + b; }
    class Count {
        total: number;
        constructor(first: number, ...rest: number[]) {
            this.total = n + first + 10 * rest.length + arguments.length;
        }
    }
    console.log(new Count(4, 5, 6).total, Count.length);
    return inner(undefined);
}
console.log(outer(40));
function guard() {}
guard.check = check
const source = [1]
function install() { guard.items = source }
install()
const again = guard
again.items[0] = undefined
function create() {
    const fn = () => 1
    fn.items = [2]
    return fn
}
const first = create(), second = create()
first.items[0] = "changed"
console.log(source[0], guard === again, first === second, second.items[0], delete guard.name)
class Reader {
    #read = () => 4
    first = this.#initial()
    #initial() { return this.#read() + 1 }
    constructor() {}
    read() { return this.#read() }
}
const reader = new Reader()
guard.peek = () => reader.read()
guard.take = function ({}) { return "present" }
console.log(reader.first, guard.peek(), guard.take(0))
for (const value of [undefined, null]) {
    try { guard.take(value) } catch (e) { console.log(e instanceof TypeError) }
}
function observe(x = arguments[1], ...tail) {
    const frame = arguments;
    const saved = frame[1];
    frame[1] = 0;
    console.log(Object.prototype.toString.call(frame), Object.keys(frame).join(","), x === tail[0], saved === tail[0]);
    try { frame.callee } catch (e) { console.log(e instanceof TypeError) }
    return saved;
}
const list = [1];
observe(undefined, list)[0] = undefined;
console.log(list[0]);
let fromDefault;
const factory = { *make(f = fromDefault = () => 4) { yield f(); } };
console.log(factory.make().next().value, fromDefault());
function counted(f, ...xs) { return f(xs[0]) + arguments.length; }
function plain(f, ...xs) { return f(xs[0]); }
function choose(count) { return count ? counted : plain; }
const values = [4];
console.log(choose(true)(inc, ...values), choose(false)(inc, ...values));
function half(n: number) { return n / 2; }
function getInc() { return inc; }
function getHalf() { return half; }
function getter(increments: boolean) { return increments ? getInc : getHalf; }
console.log(getter(true)()(8), getter(false)()(8));
let visits = 0;
function project(item) {
    if (item == null) item = {value: 7};
    return item.value;
}
function forward(value) { return project((++visits, value)); }
console.log(forward(), forward(null), forward({value: 9}), visits);
let sequence = 0;
const callbacks = JSON.parse("{}"), state = {item: left};
function capture(value) {
    return () => ({index: sequence++, captured: value, item: state.item});
}
function call(fn) { return fn(); }
callbacks.one = capture(left);
callbacks.two = capture(right);
const a = call(callbacks.one);
callbacks.change = () => { state.item = right; return a; };
if (call(callbacks.change) !== a) throw new Error("changed result");
const b = call(callbacks.one), c = call(callbacks.two);
console.log(a.index, b.index, c.index, a === b, a.item === left, b.item === right,
    b.captured === left, c.captured === right);
let marks = 0;
const holder = { get f() { marks++; return () => marks++; } };
void (holder.f, () => ++marks);
let select = x => (select = x < 0 ? v => -v : typeof x === "number" ? v => v + 2 : v => v, select(x));
console.log(select(3), select(4), marks);
function optional(n, value) { return n === 1 ? value : n === 2 ? null : undefined; }
const nil = optional(2, select), missing = optional(3, select);
console.log(nil == missing, nil === missing, optional(1, select) == select);
console.log(optional(1, 4) != 4, optional(2, 4) == optional(3, 4));
function unobserved() {}
unobserved.check = check
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "Error: boom none 3\ntrue false 3 2,3\n6 1,2,3 A-B\nnone 2 Error: small 1\nreceiver\ncb\n4\n9\n5\ncb\n3\n2\n6\ncb\n3\n2\n6\ncb\n3\n2\n2\nget\n2\n5\n5 11 false\n0 1 2 9\n1 3\n67 1\n41\nundefined true false 2 true\n5 4 present\ntrue\ntrue\n[object Arguments] 0,1 true true\ntrue\nundefined\n4 4\n7 5\n9 4\n7 7 9 3\n0 1 2 false true true true true\n5 6 1\ntrue false true\nfalse true\n"
    );
    for (body, expected) in [
        (
            r#"let total: any = 0;
            wrap(wrap(x => { total = [x]; }))(1);
            total.push("a");
            const increment = (x: number) => x + 1, steps = [increment, increment];
            for (const step of steps) total.push(step(1));
            console.log(JSON.stringify(total));"#,
            "[1,\"a\",2,2]\n",
        ),
        (
            r#"const seen: number[][] = [];
            wrap(wrap(x => { const row = [x]; seen.push(row); }))(2);
            (seen as any)[0].push("z");
            console.log(JSON.stringify(seen));"#,
            "[[2,\"z\"]]\n",
        ),
    ] {
        let run = execute(&format!(
            "const wrap = (next: (x: number) => void) => (x: number) => next(x);\n{body}"
        ))
        .await?;
        assert_eq!(run.stdout, expected, "{}", run.stderr);
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn inference_engine_specializes_generics_classes_cells_and_fixed_points() -> Result<()> {
    use std::fmt::Write;
    let mut chain = String::from("function f0(x) { return x + 1; }\n");
    for i in 1..=300 {
        writeln!(chain, "function f{i}(x) {{ return f{}(x) + 1; }}", i - 1)?;
    }
    chain.push_str("console.log(f300(0));\n");

    let mut copies =
        String::from("function inc(x){return x+1;} function twice(x){return 2*x;} const a0=[inc];");
    for i in 1..=1030 {
        writeln!(copies, "const a{i}=Array.from(a{});", i - 1)?;
    }
    copies.push_str("a1030.push(twice); console.log(a0.length, a0[0](4), a1030[1](4));");

    let mut dispatch = String::from("let n = 0;\n");
    let mut switch = String::from("function sum(k: number) { let n = 0; switch (k) {\n");
    for i in 0..600 {
        dispatch.push_str("n = n + await Promise.resolve(1);\n");
        writeln!(switch, "case {i}: n++;")?;
    }
    dispatch.push_str("console.log(n);");
    switch.push_str("} return n; } console.log(sum(0), sum(598), sum(-1));");

    let cases: &[(&str, &str, &str)] = &[
        ("late_write_through_array_copy_chain", &copies, "1 5 8\n"),
        (
            "annotated_records_preserve_callable_fields_and_captures",
            r#"
type Op = { apply: (x: string, f: (s: string) => string) => string };
function make(): Op { return { apply: (x, f) => f(x) }; }
type Decorated = { count: number, op: Op, label?: string };
function decorate(prefix: string): Decorated {
    return { op: { apply: (x, f) => f(prefix + x) }, count: prefix.length };
}
async function later(prefix: string): Promise<Op> {
    return { apply: (x, f) => f(prefix + x) };
}
function invoke(op: Op, x: string) { return op.apply(x, s => s + "!"); }
const left = decorate("a"), right = decorate("bc");
const ops: Op[] = [{ apply: (x, f) => f(x) }, { apply: (x, f) => f(x + x) }];
console.log(ops.map(op => invoke(op, "z")).join(" "));
console.log(invoke(make(), "x"), invoke(left.op, "x"), invoke(right.op, "x"),
    left.count, right.count, left.label, invoke(await later("c"), "x"));

interface Table { entries: Array<[string, () => number]> }
const table: Table = { entries: [] }
table.entries.push(["x", () => 2])
console.log(table.entries[0][0], table.entries[0][1]())
"#,
            "z! zz!\nx! ax! bcx! 1 2 undefined cx!\nx 2\n",
        ),
        (
            "empty_array_aliases_take_the_writers_element_type",
            r#"
function append<T>(items: T[], value: T) { items.push(value); }
function make(): number[] { const empty = []; return empty; }
const a = [], b = make();
a.length = 1; b["length"] = 1;
append(a, "x"); append(b, 2);
console.log(JSON.stringify(a), String(b), a[1].length, b[1] + 1);
const mixed = []; mixed.push({ n: 1 });
const replacer = (k: string, v: any) => { if (k === "") v.push("extra"); return v; };
console.log(JSON.stringify(mixed, replacer), mixed.length);
const rec = { extra: [] };
const recReplacer = (k: string, v: any) => { if (k === "extra") v.push(1); return v; };
console.log(JSON.stringify(rec, recReplacer), rec.extra.length);
"#,
            "[null,\"x\"] ,2 1 3\n[{\"n\":1},\"extra\"] 2\n{\"extra\":[1]} 1\n",
        ),
        (
            "declared_results_preserve_nested_array_storage",
            r#"
type Rows<T> = { label: string, rows: T };
function reorder(x: Rows<number[]>): { rows: number[], label: string } { return x }
async function later(xs: number[]): Promise<number[]> { return xs }
const a = new Array<number>(1,2), b = new Array<number>(3,4)
const x: Rows<number[]> = reorder({ rows: a, label: "a" })
const y: (number | undefined)[] = x.rows
const z: (number | undefined)[] = await later(b)
y[0] = undefined
z[1] = undefined
console.log(a[0], a[1], b[0], b[1])

interface Indexed { [key: string]: number[]; rows: number[] }
function indexed(xs: number[]): Indexed { return { rows: xs.map(n => n + 1) } }
const table = indexed([1, 2])
table.rows[0] = 4
console.log(table["rows"][0], table.rows[1])

interface State { pos: number; tokens: number[] }
function seed() { return 42 }
function state(empty: boolean): State {
    if (empty) return { tokens: [], pos: 0 }
    return { tokens: [seed()], pos: 0 }
}
const add = (s: State) => { s.pos++; s.tokens.push(1) }
const skip = (s: State) => { s.pos++ }
const actions: Record<string, (s: State) => void> = { add, skip }
function dispatch(s: State, key: string) { actions[key](s) }
const current = state(true)
dispatch(current, "add")
const tokens: (number | undefined)[] = current.tokens
tokens[0] = undefined
console.log(current.pos, current.tokens.length, current.tokens[0], state(false).tokens[0])
"#,
            "undefined 2 3 undefined\n4 3\n1 1 undefined 42\n",
        ),
        (
            "pop_and_slice_keep_the_element_type_across_callers",
            r#"
interface Entry { saved: number[] }
function advance(out: Entry[], saved: number[]) {
    const stack: Entry[] = [{ saved }]
    const next = stack.pop()!.saved.slice()
    next[0]++
    out.push({ saved: next })
}
const out: Entry[] = []
advance(out, new Array<number>(1).fill(2))
advance(out, out[0].saved)
console.log(out[0].saved[0], out[1].saved[0])
"#,
            "3 4\n",
        ),
        (
            "guarded_buffer_method_uses_the_current_property_and_receiver",
            r#"
const buffer = new ArrayBuffer(8);
function size() { return typeof buffer.measure === "function" ? buffer.measure(2) : buffer.byteLength; }
console.log(size());
Object.defineProperty(buffer, "measure", { value(extra) { return this.byteLength + extra; } });
console.log(size());
"#,
            "8\n10\n",
        ),
        (
            "a_diverging_argument_preserves_the_evaluated_prefix",
            r#"
function mark(s: string) { console.log(s); return 0; }
function fail(): number { throw new RangeError("failed"); }
function view() { mark("receiver"); return new DataView(new ArrayBuffer(8)); }
function keep<T>(x: T, ignored: number) { return x; }
try { view().setUint32(mark("offset"), fail(), mark("late")); } catch (e) { console.log(e.message); }
try { keep(fail(), mark("late")); } catch (e) { console.log(e.name); }
try { Object.keys(fail()); } catch (e) { console.log(e.message); }
"#,
            "receiver\noffset\nfailed\nRangeError\nfailed\n",
        ),
        (
            "a_projected_return_uses_the_actual_receiver",
            r#"
class Box {
    constructor(value) { this.stored = value }
    get value() { return this.stored }
    set value(v) { this.stored = v }
}
function project(box, n) { if (n === 0) return box.value; return project(box, n - 1) }
function reader(box) { return () => project(box, 2) }
function optional(box, flag) { if (flag) return box.value }
function fallback(box, flag) { let out = 0; if (flag) out = box.value; return out }
const s = new Box("abc"), n = new Box(21), changed = new Box(10)
console.log(reader(s)().toUpperCase(), reader(n)() + 1, s.constructor === n.constructor)
console.log(optional(s, false), optional(n, true), fallback(s, false), fallback(s, true))
function change(box, cb) { const saved = box.value; cb(); return saved }
const previous = change(changed, () => { changed.value = "now" })
console.log(previous, changed.value, n.value)
function choose(flag) { return (flag ? s : n).value.toUpperCase() }
try { console.log(choose(true)); choose(false) } catch (e) { console.log(e instanceof TypeError) }
"#,
            "ABC 22 true\nundefined 21 0 abc\n10 now 21\nABC\ntrue\n",
        ),
        (
            "operators_convert_objects_to_any_primitive",
            r#"
const three = { valueOf: () => 3n }
function minus(a, b) { return a - b }
console.log(String(minus(three, 4n)), String(minus(three, three)), minus({ valueOf: () => 3 }, "1"))
console.log(String(-three), String(~three), typeof (three * 2n))
try { minus(three, 1) } catch (error) { console.log(error instanceof TypeError) }
function below(a, b) { return a < b }
console.log(below(three, { valueOf: () => 4 }), below({ toString: () => "b" }, { toString: () => "a" }))
let text: any = "9"
text -= 1
console.log(text, "9" - "1", text + { toString: () => "!" })
function count(list, item) { return list.concat(item).length }
console.log(count([], Math.random() < 2 ? 1 : null))
"#,
            "-1 0 2\n-3 -4 bigint\ntrue\ntrue false\n8 8 8!\n1\n",
        ),
        (
            "class_fields_become_visible_in_initializer_order",
            r#"
let calls = 0, saved
class Base { set y(val) { calls += val } }
class Define extends Base { early = "y" in this; y = 2 }
class Assign extends Base { constructor() { super(); this.y = 7 } }
const own = new Define(), inherited = new Assign()
console.log(own.early, own.y, calls, Object.hasOwn(own, "y"), Object.hasOwn(inherited, "y"))
function fail(x) { saved = x; throw new Error("stop") }
class Interrupted { x = 1; early = "y" in this; y = fail(this); z = 3 }
try { new Interrupted() } catch (e) { console.log(saved.x, saved.early, "y" in saved, "z" in saved) }
"#,
            "true 2 7 true false\n1 false false false\n",
        ),
        (
            "updates_and_guards_follow_the_stored_tag",
            r#"
class Slot { constructor(value) { this.value = value } next() { return this.value++ } }
const big = new Slot(9n), text = new Slot("4")
console.log(String(big.next()), typeof big.value, String(big.value), text.next(), typeof text.value, text.value)
function flip(o: { v: number | string }, write) {
    if (typeof o.v === "number") {
        const saved = o.v
        write(o)
        console.log(typeof o.v, o.v, typeof saved, saved + 1)
    }
}
flip({v: 2}, o => { o.v = "ok" })
function check(o: { v: number | string }) {
    if (typeof o.v === "number" && (o.v = "x", true)) console.log(typeof o.v, o.v)
}
check({v: 1})
const box: { v: string | number } = { v: "a" }
function poke(o: any) { return o.x }
function relay(o: any) { return poke(o) }
const obj: any = {}
Object.defineProperty(obj, "x", { get() { box.v = 5; return 0 } })
if (typeof box.v === "string") {
    relay(obj)
    console.log(typeof box.v, String((box.v as any).length))
}
function read(flag) { let x; if (flag) x = 1; return x }
console.log(read(false), read(true))
function redeclare() {
    var x
    x = 1
    for (let i = 0; i < 2; i++) {
        console.log(x === undefined)
        var x = void 0
    }
    x = 2
    try { var x = "reset"; throw 1 }
    catch { console.log(x) }
    var x = undefined
    console.log(x === undefined)
}
redeclare()
function recover(fail) {
    const cell: { v?: string } = { v: "ok" }
    if (cell.v === undefined) return
    try {
        if (fail) { cell.v = undefined; throw 1 }
    } catch {
        return String(cell.v)
    } finally {
        console.log(cell.v === undefined)
    }
    return cell.v
}
console.log(recover(true), recover(false))
"#,
            "9 bigint 10 4 number 5\nstring ok number 3\nstring x\nnumber undefined\nundefined 1\nfalse\ntrue\nreset\ntrue\ntrue\nfalse\nundefined ok\n",
        ),
        (
            "static_accessor_without_construction",
            r#"
class Counter {
  static before = #n in Counter;
  static #n = 7;
  static '#n' = 19;
  static get count() { return this.#n; }
  static set count(n) { this.#n = n; }
}
console.log(Counter.before, Counter.count++, Counter.count, Counter['#n'], Object.keys(Counter).join());
class Early { #x = (this.#y = (console.log("rhs"), 1)); #y = 3; }
try { new Early(); } catch (e) { console.log(e instanceof TypeError); }
"#,
            "false 7 8 19 before,#n\nrhs\ntrue\n",
        ),
        (
            "static_generic_and_implicit_classes",
            r#"
class Util {
  static mark = "u";
  static label(s: string): string { return s + Util.mark; }
  static wrap(x) { return [x]; }
}
class Box {
  constructor(v) { this.v = v; }
  get value() { return this.v; }
  set value(x) { this.v = x; }
  map(f) { return f(this.v); }
  $$perryMethod_map() { return this.v; }
  toString() { return "box"; }
}
console.log("before Pair");
function mark(): number { console.log("Pair initialized"); return 2; }
class Pair {
  static before = Pair.read();
  static first = mark();
  static read() { return Pair.first; }
  static mark = Pair.first + 1;
  static scale(n: number): number { return Pair.mark * n; }
  constructor(a, b) { this.a = a; this.b = b; }
  swap() { return new Pair(this.b, this.a); }
}
console.log(Pair.before, Pair.read());
const bn = new Box(1);
const bs = new Box("a");
const numbers = [], words = [];
const numberBox = new Box(numbers), wordBox = new Box(words);
numbers.push(1);
words.push("a");
console.log(numberBox.value.length, numberBox.v[0], wordBox.v.length, wordBox.value[0]);
console.log(bn.value++, ++bn.value, String(bs));
bn.value = 5;
const swapped = new Pair(1, "x").swap();
console.log(Util.wrap(2)[0], Util.wrap("a")[0] + "!", bn instanceof Box, bs instanceof Box, bn.value, bs.map(s => s + "!"), swapped.a, swapped.b, bs.$$perryMethod_map(), Util.label("x"), Pair.scale(2));
"#,
            "before Pair\nPair initialized\nundefined 2\n1 1 1 a\n1 3 box\n2 a! true true 5 a! x 1 a xu 6\n",
        ),
        (
            "explicit_class_arguments_in_fields_and_parameters",
            r#"
class Box<T = string> {
  value: T;
  constructor(value: T) { this.value = value; }
}
class Store {
  count: Box<number> = new Box<number>(42);
}
function readCount(box: Box<number>) { return box.value + 1; }
function readText(box: Box<string>) { return box.value.length; }
console.log(readCount(new Store().count), readText(new Box<string>("okay")));
"#,
            "43 4\n",
        ),
        (
            "class_and_method_type_parameters_have_separate_scopes",
            r#"
class Box<T> {
  value: T;
  constructor(value: T) { this.value = value; }
  static empty<U>(): Set<U> { return new Set<U>(); }
  contains<T>(value: T) {
    const items = new Set<T>(); items.add(value);
    console.log(this.value); return items.has(value);
  }
}
const box = new Box(3);
const args: [string] = ["x"];
console.log(box.contains<string>(...args), box.contains(true));
function outer<T extends number>(value: T) {
  function first<T>(items: T[]): T {
    const seen = new Set<T>(); seen.add(items[0]);
    console.log(value, seen.has(items[0]));
    return items[0];
  }
  const head = function<T>(items: T[]): T { return items[0]; };
  const identity = <T>(item: T): T => item;
  return first(["xy"]).length + head<string>(["abc"]).length + identity<number>(first<number>([3]));
}
console.log(outer<number>(4));
const set = Box.empty<string>(); set.add("x"); console.log(set.has("x"));
function left<T>(): Set<T> { return new Set<T>(); }
function right<T>(): Set<T> { return new Set<T>(); }
function has(flag: boolean) {
  const make = flag ? left : right;
  const set = make<number>(); set.add(7); return set.has(7);
}
console.log(has(true), has(false));
interface Map<T> { size: T }
function label(entry: Map<string>) { return entry.size.toUpperCase(); }
console.log(label(JSON.parse<Map<string>>('{"size":"box"}')));
"#,
            "3\n3\ntrue true\n4 true\n4 true\n8\ntrue\ntrue true\nBOX\n",
        ),
        (
            "generic_promise_settles_after_specialization",
            r#"
async function contains<T>(p: Promise<T>) {
  const value = await p;
  function matches(x: T) { const s = new Set<T>(); s.add(x); return s.has(value); }
  return matches(value);
}
async function source() { return "abc"; }
console.log(await contains(source()));
async function perform<T>(items: T[], show: (item:T) => Promise<string>) {
    return await show(items[0]);
}
console.log(await perform([1], async (n: number): Promise<string> => 'n' + n));
class Gate {
  constructor() {
    this.open = null;
    this.ready = new Promise(resolve => { this.open = resolve; });
  }
}
const gate = new Gate();
gate.open("go");
console.log(await gate.ready);
async function settle(flag: boolean) { return await (flag ? Promise.resolve(7) : null); }
console.log(await settle(false), await settle(true));
function tick(v: number) { console.log(v); return v; }
try { await Promise.all([Promise.reject(tick(1)), Promise.resolve(tick(2))]); }
catch (e) { console.log("caught", e); }
async function recover(prefix: string) {
  const rejected = (e: Error) => prefix + e.message;
  return await Promise.reject(new Error("x")).then(undefined, rejected, tick(3));
}
console.log(await recover("caught:"));
interface Work { pending: Promise<number> }
const work: Work = {pending: Promise.resolve(0)};
work.pending = Promise.reject([3,5]);
try { await work.pending; } catch (reason) { console.log(String(reason)); }
async function recoverDirectly() {
  try { return await Promise.reject(1); } catch { return "recovered"; }
}
console.log(await recoverDirectly());
async function sequence(x) {
  const values = [];
  let pending;
  for (const step of [() => x, () => Promise.resolve(x + x), () => x]) {
    const result = step();
    if (pending || result instanceof Promise) {
      pending = (pending ?? Promise.resolve()).then(async () => { values.push(await result); });
    } else values.push(result);
  }
  if (pending) await pending;
  return values.join(",");
}
console.log(await sequence("5"));
let pending = null, stored = null;
async function readCached() {
    if (!pending) pending = Promise.resolve({n: 7}).then(v => { stored = v; return v; });
    return stored ? Promise.resolve(stored) : pending;
}
const item = await readCached();
console.log(item.n, item === await readCached());
async function choose(flag: boolean) {
    const reason = {code: 1};
    const failed = new Promise((_, reject) => { if (flag) reject(reason); });
    let selected = null;
    if (flag) selected = failed;
    else selected = new Promise(resolve => resolve({n: 7}));
    let order = "";
    selected.then(v => { order += v.n; }, e => { order += e === reason ? "R" : "?"; });
    queueMicrotask(() => { order += "Q"; });
    let result;
    try { result = (await selected).n; } catch (e) { result = e === reason; }
    console.log(selected === failed, order, result);
}
await choose(true);
await choose(false);
function stop(n) { throw n; }
try { [1].find(() => stop(1)); } catch (e) { console.log(e); }
try { console.log(stop(2) < stop(3)); } catch (e) { console.log(e); }
"#,
            "true\nn1\ngo\nnull 7\n1\n2\ncaught 1\n3\ncaught:x\n3,5\nrecovered\n5,55,5\n7 true\ntrue RQ true\nfalse 7Q 7\n1\n2\n",
        ),
        (
            "capture_owners_and_mutual_recursion",
            r#"
function addAll(k, arr) { return arr.map(x => x + k); }
function isEven(n) { return n === 0 ? true : isOdd(n - 1); }
function isOdd(n) { return n === 0 ? false : isEven(n - 1); }
console.log(addAll(1, [1, 2]).join(","), addAll("s", ["a", "b"]).join(","), isEven(4), isOdd(3));
function fold(n, f) { return n > 0 ? step(n - 1, f) : f(); }
function step(n, f) { return fold(n, f); }
function count(start) {
  const increment = (n: number): number => n > 0 ? increment(n - 1) : ++start;
  return fold(3, () => increment(2));
}
console.log(count(5), count(9));
interface Fields<T> { [name: string]: T }
interface Branch extends Fields<Tree> { leaf?: number }
type Tree = number | Branch;
const formatTree = (node: Tree): string => {
  if (typeof node === "number") return node.toString(16);
  return Object.keys(node).sort().map(key => key + "=" + formatTree(node[key])).join(",");
};
console.log(formatTree(JSON.parse('{"b":31,"a":{"x":16}}')));
"#,
            "2,3 as,bs true true\n6 10\na=x=10,b=1f\n",
        ),
        (
            "empty_array_cells_and_reassignment",
            r#"
function fill(list, v) { list.push(v); return list.length; }
function count(list) { return list.length; }
function makeList() { return []; }
class Bag {
  constructor() { this.items = []; }
  add(x) { this.items.push(x); }
}
const c1 = [];
const before = count(c1);
fill(c1, 7);
const c2 = [];
fill(c2, "s");
const f1 = makeList(); f1.push(1);
const f2 = makeList(); f2.push(2);
const state = { items: [] }; state.items.push("x");
const inner = []; inner.push(4);
const outer = []; outer.push(inner);
const bagN = new Bag(); bagN.add(2);
const bagS = new Bag(); bagS.add("k");
const closed = [];
const pushClosed = (v) => { closed.push(v); };
pushClosed(10); pushClosed(20);
let xs = [];
function grow() { xs.push(1); }
function reset() { xs = [2, 3]; }
grow(); reset();
function makeText() { return "oops"; }
function pushText(items) { items.push(makeText()); }
function keepArray(items) { return items; }
function readFirst(get: () => number[]) { return get()[0]; }
const isoA = []; isoA.push(1);
const isoB = []; isoB.push(2);
const aliasA = keepArray(isoA);
const aliasB = keepArray(isoB);
pushText(aliasB);
console.log(before, c1[0], c2[0], f1[0] + f2[0], state.items[0], outer[0][0], bagN.items[0], bagS.items[0], closed.length, xs.length, xs[0], readFirst(() => isoA), readFirst(() => aliasA), aliasB.length);
"#,
            "0 7 s 3 x 4 2 k 2 2 2 1 1 2\n",
        ),
        (
            "write_order_and_late_dependencies",
            r#"
function lexical() {
  let count = 0;
  const read = () => x;
  const write = () => x = ++count;
  try { write(); } catch (e) { console.log(e instanceof ReferenceError, count); }
  const Later = class { defer() { return () => x; } };
  const later = new Later().defer();
  try { later(); } catch (e) { console.log(e instanceof ReferenceError); }
  class Field { value = x; }
  let x;
  console.log(read(), write(), read(), later(), new Field().value);
  const captures = [];
  for (let i = 0; i < 2; i++) {
    const current = () => value;
    captures.push(current);
    try { current(); } catch (e) { console.log(e instanceof ReferenceError); }
    const value = i;
  }
  console.log(captures.map(f => f()).join(","));
  let n = 5;
  try { for (let n = n; n < 1; n++) {} } catch (e) { console.log(e.message); }
  try { n = ++count; const n = 4; } catch (e) { console.log(e instanceof ReferenceError, n, count); }
}
lexical();
const original = {item: "abc"};
function replace(value) { current = value; }
try { replace(original); } catch (e) { console.log(e.message); }
let current = {item: "old"};
replace(original);
function change() { current.item = 2; }
if (typeof original.item === "string") {
  change();
  console.log(typeof original.item, original.item.length, original === current);
}
const history = [];
for (let [i, j] = [0, 10], first = () => i; i < 3; ++i, ++j) {
  history.push(() => first() * 100 + i + j);
}
console.log(history.map(f => f()).join(","));
let conversions = 0;
try {
  outer: for (const n = {valueOf(){ conversions++; return 0 }}; ; n++) { continue outer; }
} catch (e) { console.log(conversions, e instanceof TypeError); }
function escape() {
  return () => hidden;
  let hidden = 1;
}
try { escape()(); } catch (e) { console.log(e instanceof ReferenceError); }
class LateField {
  constructor() { this.items = []; }
  size() { return this.items.length; }
  first() { return this.items[0]; }
  add(v) { this.items.push(v); }
}
function count(start = 3) {
  var start;
  return () => ++start;
}
const step = count();
console.log(step(), step());
for (let i = 0; i < 2; i++) {
    console.log(previous);
    var previous = i;
}
const lf = new LateField();
const beforeSize = lf.size();
lf.add("a");
let captured;
const readCap = () => captured;
console.log(readCap() === undefined);
captured = 2;
let a = null;
function setA1() { a = "x"; }
function setA2() { a = 2; }
setA1(); setA2();
let b = null;
function setB2() { b = 2; }
function setB1() { b = "x"; }
setB1(); setB2();
let c = null;
function late() { return helper(); }
function helper() { c = 3; return 0; }
c = "a";
late();
let mixed;
mixed = 1;
mixed = "a";
mixed = [1];
const ordered = { b: 1, a: "x" };
console.log(beforeSize, lf.size(), lf.first().toUpperCase(), readCap(), typeof a, a, typeof b, b, typeof c, typeof mixed, JSON.stringify(mixed), JSON.stringify(ordered));
"#,
            "true 1\ntrue\nundefined 2 2 2 2\ntrue\ntrue\n0,1\nCannot access 'n' before initialization\ntrue 5 3\nCannot access 'current' before initialization\nnumber undefined true\n10,12,14\n1 true\ntrue\n4 5\nundefined\n0\ntrue\n0 1 A 2 number 2 number 2 number object [1] {\"b\":1,\"a\":\"x\"}\n",
        ),
        (
            "annotated_fields_keep_declared_types",
            r#"
class Mode { mode: "a" | "b" = "a"; constructor(m: "a" | "b") { this.mode = m; } }
class Late { n = null; set(v) { this.n = v; } }
const late = new Late();
late.set(3);
console.log(new Mode("b").mode, late.n);
"#,
            "b 3\n",
        ),
        (
            "unknown_parameters_share_one_dynamic_instance",
            r#"
function show(x: unknown): string { return typeof x + ":" + JSON.stringify(x); }
function count(items: unknown[]): number { items.push(1); return items.length; }
function hasDefaults(options?: any) {
  return !options || (options.size === undefined && options.parse === undefined);
}
console.log(hasDefaults({ size: 1 }), hasDefaults({ parse: 1 }), hasDefaults({}));
function limit(options) { return options.end ?? options.start; }
console.log(limit({ start: 2 }), limit({ start: 2, end: 0 }));
const empty = [];
console.log(show({ a: 1 }), show([1, 2]), show("s"), show(3), show({ f: () => 1 }));
console.log(count([]), count(empty), count(empty), empty.length);
"#,
            "false false true\n2 0\nobject:{\"a\":1} object:[1,2] string:\"s\" number:3 object:{}\n1 1 2 2\n",
        ),
        (
            "closed_record_reads_follow_the_actual_receiver",
            r#"
let defaults = 0;
function read(box) {
    const {value = ++defaults} = box.item;
    return value;
}
const item = {n: 7};
const other = {n: 9};
console.log(read({item}));
Object.setPrototypeOf(item, {get value() { return this.n; }});
console.log(read({item}), read({item: other}), defaults);
const record = {a: 1, b: 2};
for (const name in record) if (record.hasOwnProperty(name)) console.log(name);
function method(name: string) { return record[name]; }
console.log(method("propertyIsEnumerable").call(record, "a"), typeof record.constructor);
const empty = {};
console.log(empty?.missing?.x);
interface Series extends Array<number> {}
interface Metrics { [key: string]: number }
function containsOne(data: Series | Metrics) {
    return [1].every(value => data.some(item => item === value));
}
console.log(containsOne([1]));
try { containsOne({some: 10}); } catch (e) { console.log(e.name); }
try { ((data: Metrics) => data.some(n => n === 1))({some: 10}); } catch (e) { console.log(e.name); }
function keys(unique) { return unique ? new Set([1]) : [1, 2]; }
for (const unique of [true, false]) {
    const k = keys(unique);
    console.log(k instanceof Set ? k.size : k.length);
}
"#,
            "1\n7 2 2\na\nb\ntrue function\nundefined\ntrue\nTypeError\nTypeError\n1\n2\n",
        ),
        (
            "implicit_conversion_calls_a_computed_method",
            r#"
const record = {a: 1, b: 2};
record[Symbol.toPrimitive] = function() { return this.a + this.b; };
console.log(Number(record));
"#,
            "3\n",
        ),
        (
            "bound_calls_preserve_receiver_arguments_and_projected_writes",
            r#"
const own = Function.prototype.call.bind(Object.prototype.hasOwnProperty);
console.log(typeof Function.prototype, Function.prototype(), own({x:1}, "x"), own({}, "x"));
function pick(index) { return this.rows[index]; }
const a = [1], b = [1], key = "bind";
const read = pick[key]({rows:[a]}, 0).bind({rows:[b]}, 1);
function invoke(holder) { return holder.read(); }
invoke({read})[0] = undefined;
console.log(read.name, read.length, a[0], b[0], own(read, "prototype"));
const apply = Function.prototype.apply.bind(function(row) { row[0] = this.value; });
apply({value: "ok"}, [b]);
const holder = JSON.parse('{"nested":{}}').nested;
const k = Symbol("slot");
holder[k] = [1];
const other = [2];
const get = (function (o) { return o.list; }).bind(null);
Reflect.apply(get, null, {0:{list:other}, length:1})[0] = undefined;
const saved = holder[k];
saved[0] = undefined;
console.log(b[0], other[0], holder[k][0]);
function Pair(x, y) { this.x = x; this.y = y; }
const ignored = {}, Bound = Pair.bind(ignored, 3), pair = new Bound(4);
console.log(Bound.length, pair.x, pair.y, pair instanceof Bound, pair instanceof Pair, own(ignored, "x"));
const gen = async function* () {};
const C = Object.getPrototypeOf(gen).constructor;
console.log(typeof C.prototype, gen instanceof C, new C() instanceof C);
class Secret {
    #x = 5;
    get() { const self = this; function inner(){return self.#x;} return inner(); }
}
const secret = new Secret();
console.log(secret.get());
try { secret.get.call({}); } catch (e) { console.log(e.name); }
"#,
            "function undefined true false\nbound bound pick 0 undefined 1 false\nok undefined undefined\n1 3 4 true true false\nobject true true\n5\nTypeError\n",
        ),
        (
            "builtin_function_values_without_closures",
            r#"
const number: any = Number;
const record: any = JSON.parse('{"x":1}');
record.toJSON = Number;
const letters: any = JSON.parse('{"0":"a","1":"b","2":"c","length":"2.5"}');
letters.toString = Array.prototype.join;
console.log(record.toJSON === globalThis.Number, letters.toString === globalThis.Array.prototype.join);
console.log(number("2"), "isFinite" in number, JSON.stringify(record), Reflect.apply(Number, null, { 0: "7", length: 1 }), `${letters}`);
"#,
            "true true\n2 true 0 7 a,b\n",
        ),
        (
            "array_like_apply_and_tonumber_without_function_values",
            r#"
const fn: any = Number;
const args: any = JSON.parse('{"0":"7","length":1}');
const big: any = 1n;
let caught = "";
try { isFinite(big); } catch (e) { caught = (e as Error).name; }
console.log(Reflect.apply(Number, null, { 0: "7", length: 1 }), fn.apply(null, args), caught);
"#,
            "7 7 TypeError\n",
        ),
        (
            "dynamic_bitwise_operators_keep_bigints_apart_from_numbers",
            r#"
const values: any[] = [6, 6n, -5n, 18446744073709551617n, "12"];
for (const a of values) {
  const row = [];
  for (const b of values) {
    try { row.push(a & b, a | b, a ^ b, a >> b, a << b & 255n); } catch (e) { row.push(e.name); }
  }
  console.log(row.join(" "));
}
const typed = (n: number): number => n | 2n;
try { typed(3); } catch (e) { console.log(e.name); }
"#,
            "TypeError TypeError TypeError TypeError TypeError\nTypeError 6 6 0 0 128 2 -1 -3 192 0 RangeError TypeError\nTypeError 2 -1 -3 -1 192 -5 -5 0 -160 255 RangeError TypeError\nTypeError 0 18446744073709551623 18446744073709551623 288230376151711744 64 18446744073709551617 -5 -18446744073709551622 590295810358705651744 0 RangeError TypeError\nTypeError TypeError TypeError TypeError TypeError\nTypeError\n",
        ),
        (
            "reflective_calls_validate_targets_before_reading_the_list",
            r#"
const target: any = JSON.parse("42");
let reads = 0;
const list = { get length() { reads++; throw new RangeError("length"); } };
let name = "";
try { Reflect.apply(target, null, list); } catch (e) { name = (e as Error).name; }
console.log(name, reads);
const visit = function(this: { offset: number }, value: number) { return this.offset + value; };
Object.defineProperty(visit, "call", { value() { throw new Error("own call"); } });
const holder = { get visit() { reads++; return visit; } };
const apply = Reflect.apply, construct = Reflect.construct;
console.log(apply(holder.visit, { offset: 10 }, [4]), reads);
function write(row) { row[0] = this.value; }
const row = [1];
write.call(...[{value:undefined}, row]);
console.log(row[0], write.apply({value:2}, [row], console.log("extra")), row[0]);
function Pair(x, y) { this.x = x; this.y = y; }
function Other() {}
for (const invalid of [null, undefined, apply, construct]) {
  try { construct(Pair, list, invalid); } catch (e) { console.log(e.name, reads); }
}
const Bound = Pair.bind({}, 1);
const result = construct(Bound, {length: 1, 0: 2}, Other);
console.log(result.x, result.y, result instanceof Other, result instanceof Pair);
"#,
            "TypeError 0\n14 1\nextra\nundefined undefined 2\nTypeError 1\nTypeError 1\nTypeError 1\nTypeError 1\n1 2 true false\n",
        ),
        ("deep_call_chain_300", chain.as_str(), "301\n"),
        ("async_dispatch", &dispatch, "600\n"),
        ("fallthrough_switch", &switch, "600 2 0\n"),
        (
            "function_identities_in_storage_and_object_methods",
            r#"
function apply(f, x) { return f(x); }
const twice = (n) => n * 2;
const holder = { f: twice };
const counter = {
  n: 0,
  bump(by) { this.n += by; return this.n; },
  offsets(xs: number[]) {
    let calls = 0;
    return xs.map((x, i, a, step = this.n) => {
      calls++;
      return x + step + calls;
    }).join(",");
  },
};
const greeter = { greet(name) { return "hi " + name; } };
function getFn() { return twice; }
function selfRef() { return selfRef; }
class FnBox { constructor() { this.op = twice; } run(x) { return this.op(x); } }
const fs = [(x) => x + 1];
counter.bump(2);
console.log(counter.offsets([1, 4]));
console.log(
  apply(twice, 4),
  apply(holder.f, 5),
  holder.f(6),
  counter.bump(3),
  greeter.greet("a"),
  getFn()(7),
  selfRef()()() === selfRef,
  new FnBox().run(8),
  fs[0](1),
);
"#,
            "4,8\n8 10 12 5 hi a 14 true 16 2\n",
        ),
        (
            "tagged_function_unions_dispatch_and_callbacks",
            r#"
const events = [];
const handlers = [() => events.push("a"), () => events.push("b")];
handlers.forEach((h) => h());
const inc = (x) => x + 1;
const dbl = (x) => x * 2;
const pick = (flag) => (flag ? inc : dbl);
function applyAll(f, xs) { return xs.map(f); }
const f0 = pick(true);
const f1 = pick(false);
let chosen = inc;
chosen = dbl;
const dynamicHandlers = [];
let added = false;
function addMore() {
  if (!added) {
    added = true;
    dynamicHandlers.push(() => events.push("c"));
  }
}
dynamicHandlers.push(addMore);
for (let i = 0; i < dynamicHandlers.length; i++) {
  dynamicHandlers[i]();
}
class FnHolder {
  constructor(f) { this.f = f; }
  run(x) { return this.f(x); }
}
const h1 = new FnHolder(f0);
const h2 = new FnHolder(f1);
let selections = 0;
function select(flag) { selections++; return pick(flag); }
const empty: number[] = [];
empty.map(select(true));
const mapped = [3, 4].map(select(false));
function counter(start, indexed) {
  let n = start;
  return indexed ? (x, i) => x + i + ++n : x => x + ++n;
}
const short = counter(0, false), long = counter(10, true);
console.log([2, 2].map(short).join(","), [2, 2].map(long).join(","), short(1, 9));
console.log(
  events.join(","),
  f0(3),
  f1(3),
  chosen(4),
  applyAll(f0, [1, 2]).join(","),
  applyAll(f1, [3]).join(","),
  h1.run(5),
  h2.run(5),
  selections, mapped.join(","),
);
"#,
            "3,4 13,15 4\na,b,c 4 6 8 2,3 6 6 10 2 6,8\n",
        ),
        (
            "callable_array_writes_through_aliases_and_parameters",
            r#"
function inc(x: number) { return x + 1; }
function twice(x: number) { return x * 2; }
function scale(n: number) { return (x: number) => x * n; }
function append(fs: ((x: number) => number)[], f) { fs.push(f); }
function forward(fs, f) { append(fs, f); }
function identity(fs) { return fs; }
function replace(fs, f) { fs[0] = f; }
function replaceEither(flag, a, b, f) { (flag ? a : b)[0] = f; }
const a = [inc], b = [inc];
const alias = a;
forward(alias, twice);
forward(identity(b), twice);
const triple = scale(3);
append(a, triple);
replace(identity(b), triple);
console.log(a[0](4), alias[1](4), a[2](4), b[0](4), b[1](4));
console.log(a.length, b.length, a[2] === b[0], b[0] === scale(3));
replaceEither(false, a, b, twice);
const copy = [...a];
copy.push(...[twice]);
const from = Array.from(copy);
from[0] = twice;
console.log(a[0](4), b[0](4), copy[3](4), from[0](4), a.length);
const other = [twice];
replaceEither(false, a, other, triple);
console.log(other[0](4), a[0](4));
const src = [inc];
const filtered = src.slice().filter(() => true);
filtered.push(twice);
const joined = src.concat([triple]).toReversed();
console.log(filtered[1](4), joined[0](4), joined[1](4), src.length);
"#,
            "5 8 12 12 8\n3 2 true false\n5 8 8 8 3\n12 5\n8 12 5 1\n",
        ),
        (
            "escaping_closures_environments_boxed_captures_and_equality",
            r#"
function scale(k) {
  return (x) => x * k;
}
function slot(k) {
  let current = scale(k);
  return { read: () => current, replace: (n) => { current = scale(n); } };
}
function counter() {
  let n = 0;
  return () => ++n;
}
function pair() {
  let n = 0;
  return [() => ++n, () => n];
}
function boxedParam(n) {
  return () => ++n;
}
function stash(f) {
  const alias = f;
  return [alias];
}
const base = (x) => x + 10;
function pickFn(flag, k) {
  return flag ? scale(k) : base;
}
function selfRet(k) {
  let count = k;
  const f = () => {
    count++;
    return f;
  };
  return { f, get: () => count };
}
function nestedInline(start) {
  let acc = start;
  return (xs) => xs.map((x) => {
    acc += x;
    return acc;
  });
}

const holder = slot(2);
const first = holder.read();
holder.replace(3);
console.log(first(5), holder.read()(5), first === holder.read());
const s3 = scale(3);
const s3b = scale(3);
const c1 = counter();
const c2 = counter();
const p = pair();
const bp = boxedParam(10);
const stashed = stash(() => 7);
const u1 = pickFn(true, 4);
const u2 = pickFn(false, 4);
const sr = selfRet(0);
const sf = sr.f;
const sget = sr.get;
const sfAfter = sf()();
const ni = nestedInline(5);

console.log(
  s3(2),
  c1(),
  c1(),
  c2(),
  p[0](),
  p[1](),
  p[0](),
  p[1](),
  bp(),
  bp(),
  stashed[0](),
  [1, 2].map(s3).join(","),
  [1, 2].map(scale(5)).join(","),
  [1, 2].map(u1).join(","),
  [1, 2].map(u2).join(","),
  s3 === s3,
  s3 === s3b,
  s3 !== s3b,
  u1 === u1,
  u1 === u2,
  u2 === u2,
  sfAfter === sf,
  sget(),
  ni([1, 2, 3]).join(","),
);
"#,
            "10 15 false\n6 1 2 1 1 1 2 2 11 12 7 3,6 5,10 4,8 11,12 true false true true false true true 2 6,8,11\n",
        ),
        (
            "erased_function_values_preserve_evaluation_order",
            r#"
let trace = "";
function id(n) { return n; }
function other(n) { return -n; }
function get(label) { trace += label; return id; }
function num(label) { trace += label; return 2; }
function apply(a, f, b) { return f(a + b); }
function last(n, f) { return f(n); }
function only(f) { trace += "n"; return f(1); }
function forward(f) { return use(f); }
function use(f) { return f(2) + ["ok"].map(f)[0]; }
console.log(forward(id));
const same = get("a") === get("b");
const distinct = get("c") !== other;
const obj = { first: num("d"), middle: get("e"), last: num("f"), end: get("g") };
const result = apply(num("h"), get("i"), num("j"));
const tail = last(num("k"), get("l"));
only(get("m"));
let reads = 0;
function make(n) { return { x:n, f:function(a) { return this.x + a + n; } }; }
const receiver = make(2);
function getReceiver() { reads++; return receiver; }
getReceiver().f(0);
console.log(getReceiver().f(1), reads);
class Runner { static run(f, n) { return f(n); } set callback(f) { trace += f(3); } }
function choose(flag) { return flag ? id : other; }
console.log(Runner.run(get("o"), num("p")), Runner["run"](choose(false), num("q")));
const runner = new Runner(); runner.callback=get("r");
console.log(trace, same, distinct, obj.first, obj.end(1), result, tail);
"#,
            "2ok\n5 2\n2 -2\nabcdefghijklmnopqr3 true true 2 1 4 2\n",
        ),
        (
            "loop_let_boxes_nullable_functions_typeof_and_wide_objects",
            r#"
function makeLoopFns() {
  const fs = [];
  for (let i = 0; i < 3; i++) {
    fs.push(() => i);
    i += 0;
  }
  return fs;
}
const modLoopFns = [];
for (let i = 0; i < 3; i++) modLoopFns.push(() => i);
function* steps() {
  for (let k = 0; k < 2; k++) {
    for (let i = 0; i < 6; [i] = [i + 1]) { yield () => i; i++; }
  }
}
const writtenHeads = [
  (fs) => { for (let i = 0, j = 4; i < 4; i++, j--) { fs.push(() => i + j); (i) += 1; } },
  (fs) => { for (let started = 2; (fs.push(() => started), started < 5); started++) started++; },
  (fs) => { for (let i = 0; i < 6; i++) { fs.push(() => i); [i] = [i + 2]; } },
  (fs) => { for (let i = 0; i++ < 2; ) fs.push(() => i); },
  (fs) => { for (let i = 0; i < 2; i++) fs.push(() => ++i); },
  (fs) => { for (let i = 0, f = () => i; i < 2; i++) fs.push(f); },
  (fs) => { for (let i = 0; i < 4; i++) { fs.push(() => i); if (i == 1) i = [2].join(); } },
];
function redeclare(n) {
  let seen = "";
  var held;
  for (let i = 0; i < n; i++) {
    var held = undefined;
    seen += typeof held;
    held = [i];
    seen += held.length;
  }
  return seen;
}
function readHeads(run) {
  const fs = [];
  run(fs);
  return fs.map((f) => f()).join(",");
}

function maybeFn(b) { return b ? () => 1 : null; }
function runOpt(cb) { if (cb) return cb(2); return 0; }
const mf1 = maybeFn(true);
const mf2 = maybeFn(false);
let ifRes = -1;
if (mf1) ifRes = mf1();
let unguardedErr = "none";
try { mf2(); } catch (e) { unguardedErr = "TypeError"; }

const f0 = () => 1;
const arr0 = [f0];
const wide = {
  p0: 0, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7, p8: 8, p9: 9,
  p10: 10, p11: 11, p12: 12, p13: 13, p14: 14, p15: 15, p16: 16, p17: 17, p18: 18, p19: 19,
  p20: 20, p21: 21, p22: 22, p23: 23, p24: 24, p25: 25, p26: 26, p27: 27, p28: 28, p29: 29,
  p30: 30, p31: 31, p32: 32, p33: 33, p34: 34, p35: 35, p36: 36, p37: 37, p38: 38, p39: 39,
  p40: 40, p41: 41, p42: 42, p43: 43, p44: 44, p45: 45, p46: 46, p47: 47, p48: 48, p49: 49,
  p50: 50, p51: 51, p52: 52, p53: 53, p54: 54, p55: 55, p56: 56, p57: 57, p58: 58, p59: 59,
  p60: 60, p61: 61, p62: 62, p63: 63, p64: 64, p65: 65, p66: 66, p67: 67, p68: 68, p69: 69,
  m: f0,
};
console.log(
  makeLoopFns().map((f) => f()).join(","),
  modLoopFns.map((f) => f()).join(","),
  writtenHeads.map(readHeads).join(" "),
  [...steps()].map(f => f()).join(),
  redeclare(2),
  eval("[4, 5]").length,
  mf1 ? mf1() : -1,
  mf2 ? mf2() : -1,
  ifRes,
  runOpt((x) => x * 3),
  runOpt(undefined),
  unguardedErr,
  typeof f0,
  typeof arr0[0],
  typeof wide.m,
  typeof mf1,
  typeof mf2,
  wide.p69,
  wide.m(),
);
"#,
            "0,1,2 0,1,2 5,6 3,5,6 2,5 1,2 1,2 0,0 0,2,3 1,3,5,1,3,5 undefined1undefined1 2 1 -1 1 6 0 TypeError function function function function object 69 1\n",
        ),
        (
            "recursive_env_classes_identity_widening_and_class_field_init",
            r#"
function middleware(next, step) { return x => step(x, next); }
let handle = x => [x];
handle = middleware(handle, (x, next) => next(x + 1).concat(["a"]));
handle = middleware(handle, (x, next) => next(x * 2).concat(["b"]));
console.log(handle(3).join(","));
function wrap(f, k) { return () => f() + k; }
function build(n, base) {
  let g = base;
  for (let i = 1; i <= n; i++) g = wrap(g, i);
  return g;
}
function upTo(limit) {
  const step = (i) => (i >= limit ? i : step(i + 1));
  return step;
}
function parity() {
  const even = (n) => (n === 0 ? true : odd(n - 1));
  const odd = (n) => (n === 0 ? false : even(n - 1));
  return [even, odd];
}
function runHandlers() {
  const handlers = [];
  let count = 0;
  const on = (h) => handlers.push(h);
  on(() => { count++; if (count < 3) on(() => { count += 10; }); });
  for (let i = 0; i < handlers.length; i++) handlers[i]();
  return count + ":" + handlers.length;
}
let calls = 0;
function mk(k) { calls++; return () => k; }
function mk2(k) { calls++; return () => k * 10; }
class Holder {
  h = mk(1);
  constructor(b) { if (b) this.h = mk2(2); }
}
const plainWide = {
  p0: 0, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7, p8: 8, p9: 9,
  p10: 10, p11: 11, p12: 12, p13: 13, p14: 14, p15: 15, p16: 16, p17: 17, p18: 18, p19: 19,
  p20: 20, p21: 21, p22: 22, p23: 23, p24: 24, p25: 25, p26: 26, p27: 27, p28: 28, p29: 29,
  p30: 30, p31: 31, p32: 32, p33: 33, p34: 34, p35: 35, p36: 36, p37: 37, p38: 38, p39: 39,
  p40: 40, p41: 41, p42: 42, p43: 43, p44: 44, p45: 45, p46: 46, p47: 47, p48: 48, p49: 49,
  p50: 50, p51: 51, p52: 52, p53: 53, p54: 54, p55: 55, p56: 56, p57: 57, p58: 58, p59: 59,
  p60: 60, p61: 61, p62: 62, p63: 63, p64: 64, p65: 65, p66: 66, p67: 67, p68: 68, p69: 69,
};
const [e, o] = parity();
const zero = () => 0;
function counter(n) { return () => ++n; }
const next = counter(10);
const left = build(2, next);
const right = build(2, next);
const saved = [left, right, next];
console.log(saved[0] === left, left === right, [1, 2].map(left).join(","), next(), right(), saved[0]());
console.log(
  build(3, zero)(),
  build(4, zero)(),
  upTo(5)(0),
  e(4),
  o(4),
  e(3),
  runHandlers(),
  new Holder(true).h(),
  new Holder(false).h(),
  calls,
  plainWide.p69,
  [() => 11, () => 22][1](),
);
"#,
            "7,a,b\ntrue false 14,15 13 17 18\n6 10 5 true false false 11:2 20 1 3 69 22\n",
        ),
        (
            "promise_operand_order_and_finally_rejection",
            r#"
let trace = "";
function identity(value) { return value; }
function handler() { trace += "h"; return identity; }
function addOne(value) { return value + 1; }
function optional(flag) { return flag ? addOne : null; }
function extra(tag) { trace += tag; return 0; }
function executor(resolve) { trace += "x"; resolve(4, extra("s")); }
function makeExecutor() { trace += "e"; return executor; }
function optionalExecutor(flag) { return flag ? executor : null; }
class Ticket {
  ready: Promise<number> = new Promise<number>(resolve => resolve(6)).then(n => n + 1);
}
async function verify() {
  try { new Promise(optionalExecutor(false)); } catch (e) { trace += "t"; }
  const p = new Promise(makeExecutor(), extra("a"));
  const value = await p.then(handler(), null, extra("b")).then(17);
  const clear = () => clearTimeout(undefined, extra("c"));
  clear();
  const rejection = await p.finally(() => Promise.reject(new Error("override"))).catch(e => e.message);
  console.log(trace, value, rejection, await p.then(optional(false)), await p.then(optional(true)),
    await new Ticket().ready, clearTimeout(undefined) === undefined);
}
await verify();
"#,
            "teaxshbc 4 override 4 5 7 true\n",
        ),
        (
            "conditional_evaluation_in_fields_defaults_and_lazy_operands",
            r#"
let calls = 0;
function hit(value: number): number { calls++; return value; }
function fallback(value: number | undefined = undefined) {
  if (value == undefined) value = 19;
  return value ?? 0;
}
console.log(fallback(), fallback(4));
class Counter {
  seed = hit(5);
  field = 1 + (this.seed === 5 ? hit(this.seed) : hit(100));
  read(value = 1 + (this.seed === 5 ? hit(this.field) : hit(100))) { return value; }
}
async function lazy(run: boolean, c: Counter) {
  return run && (1 + (c.seed === 5 ? await Promise.resolve(hit(c.field)) : hit(100))) > 0;
}
const c = new Counter();
console.log(c.field, calls);
console.log(c.read(20), calls);
console.log(c.read(), calls);
console.log(await lazy(false, c), calls);
console.log(await lazy(true, c), calls);
function read(a: number[]) {
  const x = a[0], n = a.length;
  const result: number | string = x ?? "missing";
  console.log(n === 0 ? x : 7, x && 1, n && x, x || 3, n || x, x ?? 4, undefined ?? x, result, x && "ok");
}
read([]);
read([0]);
read([6]);
class Bucket<T> {
  values: T[] = [];
  selected = this.values.length === 0 ? this.values : [];
  constructor(value: T) { this.selected.push(value); }
}
console.log(new Bucket<number>(42).selected[0], new Bucket<string>("ok").selected[0]);
"#,
            "19 4\n6 2\n20 2\n7 3\nfalse 3\ntrue 4\nundefined undefined 0 3 undefined 4 undefined missing undefined\n7 0 0 3 1 0 0 0 0\n7 1 6 6 1 6 6 6 ok\n42 ok\n",
        ),
        (
            "promise_combinators_reject_abrupt_iteration_after_evaluating_arguments",
            r#"
const input: any = JSON.parse("1");
let combined: Promise<unknown[]> | undefined;
try { combined = Promise.all(input); console.log("returned"); }
catch { console.log("threw"); }
await combined?.catch(e => console.log(e instanceof TypeError));
await Promise.race(false).catch(e => console.log(e instanceof TypeError));
function* broken() { yield Promise.resolve(1); throw new Error("step"); }
const outcome = Promise.all(broken());
console.log("opened");
await outcome.catch(e => console.log(e.message));
function* items() { yield 1; yield Promise.resolve(2); }
const all: Promise<unknown[]> = Promise.all(items());
console.log((await all).join(","), String(await Promise.race([Promise.resolve(1), JSON.parse("2")])));
function fail() { throw new Error("argument"); }
try { Promise.race(fail()); } catch (e) { console.log(e.message); }
"#,
            "returned\ntrue\ntrue\nopened\nstep\n1,2 1\nargument\n",
        ),
        (
            "promise_handles_keep_their_constructor_instance",
            r#"
function job(value) {
  let send;
  const promise = new Promise(resolve => { send = resolve; });
  return { send: () => send(value), promise };
}
const first = job(42);
const second = job("ok");
second.send();
first.send();
console.log(await first.promise, await second.promise);
function ready<T>(value: T) { return new Promise<T>(resolve => resolve(value)); }
const count = ready(42);
const wide: Promise<number | undefined> = count;
console.log(count === wide, await wide);
const row = {list:[1], tag:"stored"};
const saved = new Promise<{list:number[]}>(resolve => resolve(row));
async function read(): Promise<{list:(number | undefined)[]}> { return saved; }
const result = await read();
result.list[0] = undefined;
console.log(row === result, row.list[0], row.tag);
const callback = new Promise<() => number>(resolve => resolve(() => 7));
console.log((await callback)());
let rejectAgain;
const thenable = { get then() { rejectAgain("late"); return resolve => resolve(9); } };
const adopted = new Promise((resolve, reject) => {
  rejectAgain = reject;
  resolve(thenable);
  throw new Error("late");
});
console.log(await adopted);
let reads = 0;
const value = { get then() { ++reads; return undefined; } };
const input = Promise.resolve(value);
console.log(await input === value, await Promise.race([input]) === value, reads);
let send: any;
const cycle = new Promise(resolve => { send = resolve; });
send(cycle);
try { await cycle; } catch (e) { console.log(e.name); }
let release;
const pending = new Promise<number>(resolve => { release = resolve; });
const reaction: Promise<number> = pending.then(() => reaction);
release(1);
try { await reaction; } catch (e) { console.log(e instanceof TypeError); }
let recovered;
recovered = Promise.reject("reason").then(undefined, () => recovered);
try { await recovered; } catch (e) { console.log(e instanceof TypeError); }
async function loop(): Promise<number> { await 0; return recursive; }
const recursive = loop();
try { await recursive; } catch (e) { console.log(e instanceof TypeError); }
"#,
            "42 ok\ntrue 42\ntrue undefined stored\n7\n9\ntrue true 2\nTypeError\ntrue\ntrue\ntrue\n",
        ),
        (
            "settlement_preserves_bound_and_density_dependencies",
            r#"
async function aliases() {
  const values = [1, 2, 3];
  const pending = new Promise<number[]>(resolve => setTimeout(() => resolve(values), 1));
  const delivered = await pending;
  delivered.pop();
  console.log(values[2] ?? -1);
  const sparse = [1, 2, 3];
  const [picked] = await Promise.all([new Promise<number[]>(resolve => resolve(sparse))]);
  picked[10] = 4;
  console.log(sparse.length, 5 in sparse);
  const key = { index: 1 };
  const lookup = [10, 20];
  const alias = await new Promise<{ index: number }>(resolve => resolve(Promise.resolve(key)));
  alias.index = 5;
  console.log(lookup[key.index] ?? -1);
}
await aliases();
"#,
            "-1\n11 false\n-1\n",
        ),
        (
            "guest_settled_promises_and_global_timers",
            r#"
type __PerryTimer = { label: string };
function readLabel(value: __PerryTimer) { return value.label; }
async function dispatch(flag) {
  const transform = flag ? (value) => value + 2 : (value) => value * 2;
  const result = await Promise.resolve(5).then(transform);
  const timer = await new Promise(resolve => {
    const done = flag ? () => resolve(3) : () => resolve(7);
    setImmediate(done);
  });
  return result + timer;
}
let order = "";
function ignored(value: number) { order += "ran"; }
function selectCallback() { order += "c"; return ignored; }
function timerArgument(label: string) { order += label; return 1; }
async function main() {
  clearTimeout(setTimeout(selectCallback(), timerArgument("d"), timerArgument("a")));
  await new Promise(resolve => setTimeout(() => resolve(1)));
  const immediate = await new Promise((resolve) => resolve(41 + 1));
  const delayed = await new Promise((resolve) => {
    setTimeout(() => resolve("later"), 5);
  });
  const withArgs = await new Promise((resolve) => {
    setTimeout((a, b) => resolve(a + b), 2, 10, 20);
  });
  const caught = await new Promise((_, reject) => {
    reject(new Error("boom"));
  }).catch((e) => e.message);
  const rejected = new Promise((_, reject) => reject(new Error("forwarded")));
  const forwarded = await rejected.then(n => n).then().catch(e => e.message);
  const thrown = await new Promise(() => {
    throw new Error("sync-fail");
  }).catch((e) => e.message);
  const fromHandler = await new Promise(r => r(1)).then(() => { throw new Error("reaction"); }).catch(e => e.message);
  const chained = await new Promise((resolve) => resolve(3))
    .then((n) => new Promise((resolve) => setTimeout(() => resolve(n * 4), 2)))
    .then((n) => n + 1);
  const log = [];
  const finOk = await new Promise((resolve) => resolve("ok")).finally(() => {
    log.push("f1");
  });
  const finErr = await new Promise((_, reject) => reject(new Error("bad")))
    .finally(() => {
      log.push("f2");
    })
    .catch((e) => e.message);

  let cancelledRan = false;
  const cancelled = setTimeout(() => {
    cancelledRan = true;
  }, 50);
  setTimeout(() => clearTimeout(cancelled), 1);

  const ticks = await new Promise((resolve) => {
    let count = 0;
    let id;
    id = setInterval(() => {
      count++;
      if (count === 3) {
        clearInterval(id);
        resolve(count);
      }
    }, 2);
  });

  const thisMatches = await new Promise((resolve) => {
    let handle;
    handle = setTimeout(function () {
      resolve(this === handle);
    }, 2);
  });

  const imm = await new Promise((resolve) => {
    setImmediate((v) => resolve(v), "imm");
  });

  console.log(
    order, immediate,
    delayed,
    withArgs,
    caught,
    forwarded,
    fromHandler,
    thrown,
    chained,
    finOk,
    finErr,
    log.join(","),
    cancelledRan,
    ticks,
    thisMatches,
    imm,
    readLabel({label: "user"}),
    await dispatch(true), await dispatch(false),
  );
}
await main();
"#,
            "cda 42 later 30 boom forwarded reaction sync-fail 13 ok bad f1,f2 false 3 true imm user 10 17\n",
        ),
        (
            "completion_follows_folded_and_infinite_control_flow",
            r#"
const STRICT = true, FAIL = true;
function code(kind: string) { switch (kind) { case "a": return 1; case "b": return 2; } }
function size(text?: string) { if (text === undefined) { if (STRICT) return -1; } return text.length; }
function check(n: number) { if (FAIL) throw new Error("bad " + n); }
function run() { try { check(1); return "returned"; } catch (e) { return (e as Error).message; } }
function pick(n: number) { if (n > 0) return n; throw new RangeError("negative"); return; }
function serve(n: number) { let i = 0; while (true) { if (++i === n) return i; } console.log("never"); }
function spin(limit: number) { let i = 0; do { if (++i >= limit) return i; } while (true); }
console.log(code("a").toFixed(1), code("z") === undefined, size("hello"), size(), run(), pick(7) * 2, serve(3), spin(4) + 1);
"#,
            "1.0 true 5 -1 bad 1 14 3 5\n",
        ),
        (
            "functions_without_storage_leave_the_other_values_and_effects",
            r#"
type Fn = (x: number) => number;
let calls = 0;
function twice(x: number) { return x * 2; }
function between(a: number, f: Fn, b: number) { return a - f(b); }
function mixed(a: number, f: Fn, b: number) { return (x: number) => f(a) * 100 + b * 10 + x; }
function pick(n: number) { calls += n; return twice; }
function run(n: number) { return [between(n, twice, n + 1), mixed(n, twice, n + 2)(n), pick(n)(n), calls].join(); }
console.log(run(3), run(4));
"#,
            "-5,653,6,3 -6,864,8,7\n",
        ),
        (
            "a_write_without_storage_checks_its_receiver_after_the_value",
            r#"
let calls = 0;
function twice(x: number) { return x * 2; }
function value(fails: boolean) { calls++; if (fails) throw new RangeError("value"); return twice; }
function write(present: boolean, absent: null | undefined, fails: boolean) {
    const r = present ? { f: twice, x: 1 } : absent;
    try { r!.f = value(fails); return "written"; } catch (e) { return (e as Error).name; }
}
for (const absent of [null, undefined])
    console.log(write(true, absent, false), write(false, absent, false), write(true, absent, true), write(false, absent, true), calls);
function constant(present: boolean) {
    const r = present ? { f: twice, x: 1 } : undefined;
    try { r!.f = twice; return "written"; } catch (e) { return (e as Error).name; }
}
console.log(constant(true), constant(false));
"#,
            "written TypeError RangeError RangeError 4\nwritten TypeError RangeError RangeError 8\nwritten TypeError\n",
        ),
    ];
    for &(name, source, expected) in cases {
        let run = execute(source)
            .await
            .with_context(|| format!("compiling case {name}"))?;
        assert!(run.ok, "case {name} failed: {}", run.stderr);
        assert_eq!(run.stdout, expected, "case {name} output mismatch");
    }
    let parameters = (0..64)
        .map(|i| format!("a{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let arguments = (0..64).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let run = execute(&format!("function f({parameters}, cb) {{ return cb(a63); }} console.log(f({arguments}, n => n + 1));")).await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "64\n");
    Ok(())
}
