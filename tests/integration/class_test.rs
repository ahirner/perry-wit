use crate::core_program::Program;
use crate::node_oracle::assert_numbers;

#[test]
fn derived_constructors_initialize_the_receiver_in_heritage_order() -> anyhow::Result<()> {
    assert_numbers(
        r#"
let steps = "";
function mark(s: string, n: number) { steps += s; return n; }
class Base {
    value = mark("a", 1);
    constructor(n: number) { steps += "b"; this.value = n; }
    read() { return this.value; }
}
const Middle = class extends Base { extra = mark("c", 2); };
class Leaf extends Middle {
    leaf = mark("d", 3);
    constructor(n: number) { super(mark("x", n)); steps += "e"; }
    read() { return super.read() + this.extra + this.leaf; }
}
class Last extends Leaf { last = mark("f", 4); }
class Root {
    marker = 1;
    check() { return super.toString() === "[object Object]" && super.hasOwnProperty("marker"); }
}
class RootChild extends Root {}
function readBase(value: Base) { return value.read(); }
export function run(): number {
    const item = new Last(37);
    const child = new RootChild();
    const dynamic: any = JSON.parse('{"marker": 1}');
    if (!child.check() || !dynamic.hasOwnProperty("marker") || dynamic.toString() !== "[object Object]") return -2;
    return steps === "xabcdef" && item instanceof Base && item instanceof Leaf ? readBase(item) : -1;
}
"#,
        &[("run", &[], 42.0)],
    )?;
    // A class declared in a function is a new class per call, which inherits from its parent.
    // The program has no top-level statements, so reading `name` alone runs the initializer.
    assert_numbers(
        r#"
class Base { n: number; constructor(n: number) { this.n = n; } read() { return this.n; } }
function local(k: number) { class Local extends Base { read() { return super.read() + k; } } return Local; }
export function run(): number {
    const Made = local(2);
    return new Made(30).read() + new (local(4))(4).read() + Made.name.length - (Made === local(2) ? 100 : 0);
}
"#,
        &[("run", &[], 45.0)],
    )
}

#[test]
fn optional_instance_checks_preserve_values_and_exceptions() -> anyhow::Result<()> {
    assert_numbers(
        r#"
class Box { value = 7; }
class Other { value = 13; }
class Credit { score() { return 7; } }
class Debit { score() { return -13; } }
export function mixed() {
    const values: (Credit | Debit)[] = [new Credit()];
    values.push(new Debit());
    return values[0].score() === 7 && values[1].score() === -13 ? 1 : 0;
}
function read(value) {
    if (value instanceof Box) return value.value;
    if (value instanceof Other) return value.value + 10;
    return value === null ? -2 : value === undefined ? -1 : -3;
}
function classify(values, index: number) { return read(values[index]); }
export function boxes(index: number) { return classify([new Box(), null, undefined], index); }
export function others(index: number) { return classify([new Other()], index); }
export function record(index: number) { return classify([{ value: 19 }], index); }
function testError(value) { return value instanceof TypeError ? 2 : value instanceof Error ? 1 : 0; }
export function errors(index: number) { return testError([new RangeError("range")][index]); }
function fail(): Box { throw new RangeError("operand"); }
export function throwing() {
    try { return fail() instanceof Other ? 1 : 0; }
    catch (error) { return error instanceof RangeError ? 2 : -1; }
}
"#,
        &[
            ("mixed", &[], 1.0),
            ("boxes", &[0.0], 7.0),
            ("boxes", &[1.0], -2.0),
            ("boxes", &[2.0], -1.0),
            ("boxes", &[3.0], -1.0),
            ("others", &[0.0], 23.0),
            ("others", &[1.0], -1.0),
            ("record", &[0.0], -3.0),
            ("record", &[1.0], -1.0),
            ("errors", &[0.0], 1.0),
            ("errors", &[1.0], 0.0),
            ("throwing", &[], 2.0),
        ],
    )
}

#[test]
fn constructor_arguments_decide_unfixed_parameter_layouts() -> anyhow::Result<()> {
    assert_numbers(
        r#"
class Counter { #value; constructor(n) { this.#value=n; } next() { this.#value+=1; return this.#value; } }
class Keys {
    count: number;
    constructor(source: object, extra: any, rest: {}, items: any[]) {
        this.count = Object.keys(source).length + Object.keys(extra).length + Object.keys(rest).length + items.length;
    }
}
class Applied { n: number; constructor(f: (x: number) => number) { this.n = f(2); } }
class Mapped<T> { value; constructor(x: T, f: (v: T) => number) { this.value = f(x); } }
class Collected { values; constructor(label: string, ...values) { this.values = values; } }
const sum = (values: Iterable<number>) => { let total = 0; for (const value of values) total += value; return total; };
class Patch { constructor(view: object) { Object.defineProperty(view, Symbol.iterator, { value() { return [7, 8].values(); } }); } }
class Held { view; constructor(view) { this.view = view; } total() { return sum(this.view); } }
class Append { constructor(items: any) { items.push("s"); } }
class Defaulted { n: number; constructor(n: any = 3) { this.n = n; } }
class Link { n: number; constructor(n: any, prev: { n: number }) { this.n = n + prev.n; } }
function chain(i: number, prev: any): number { return i === 0 ? prev.n : chain(i - 1, new Link(i, prev)); }
class Tagged { v; constructor(v) { this.v = v; } }
class Unbuilt { v; constructor(v) { this.v = v; } }
class Stack { items; constructor(items) { this.items = items; } size() { return this.items.length; } }
class Bag { items; }
export function run() {
    const counter = new Counter(41);
    return counter.next() + Object.keys(counter).length;
}
export function keys() {
    return new Keys({ a: 1 }, { b: "x", c: [2] }, [3], [{ d: 4 }, "e"]).count + new Keys({}, 5, {}, []).count;
}
export function applied() { return new Applied((x) => x * 3).n; }
export function mapped(): number {
    const text = new Mapped<string>("abc", s => s.length);
    const number = new Mapped(17, n => n + 5);
    return text.value * 100 + number.value;
}
export function collected(): number {
    const pair = new Collected("numbers", 5, 6);
    const word = new Collected("text", "abc");
    const empty = new Collected("empty");
    if (pair.values.length !== 2 || empty.values.length !== 0 || word.values[0] !== "abc") return -1;
    return pair.values[0] + pair.values[1];
}
export function views() {
    const patched = new Int32Array([1, 2]);
    const plain = new Int32Array([3, 4]);
    new Patch(patched);
    const held = new Held(plain);
    new Patch(plain);
    return sum(patched) * 100 + held.total();
}
export function appended() {
    const items: any[] = [1];
    new Append(items);
    return items.length;
}
export function defaulted(): number {
    const annotated: Defaulted = new Defaulted(42);
    const boxed: any[] = [annotated, new Defaulted(), new Defaulted(undefined)];
    return boxed[0].n + boxed[1].n * 100 + boxed[2].n * 1000;
}
export function chained() { return chain(2, new Link(3, { n: 0 })); }
export function escaped(): number {
    const constructor: any = Tagged;
    return new constructor("s").v.length + new Tagged(7).v;
}
export function arrays() {
    const none: Unbuilt | undefined = undefined;
    const tuple = new Bag();
    tuple.items = [{ d: 4 }, "e"];
    const empty = new Bag();
    empty.items = [];
    return new Stack([1, 2]).size() * 1000 + new Stack([]).size() * 100 + tuple.items.length * 10 + empty.items.length + (none === undefined ? 10000 : 0);
}
"#,
        &[
            ("run", &[], 42.0),
            ("keys", &[], 6.0),
            ("applied", &[], 6.0),
            ("mapped", &[], 322.0),
            ("collected", &[], 11.0),
            ("views", &[], 1515.0),
            ("appended", &[], 2.0),
            ("defaulted", &[], 3342.0),
            ("chained", &[], 6.0),
            ("escaped", &[], 8.0),
            ("arrays", &[], 12020.0),
        ],
    )
}

#[test]
fn class_calls_preserve_evaluation_order_and_finite_nesting() -> anyhow::Result<()> {
    assert_numbers(
        r#"
let step=0;
function next() { step+=1; return step; }
class Counter {
    optional?:number;
    uninitialized:number|undefined;
    initialized?:number=9;
    callback!:()=>number;
    field:number=next();
    arg:number;
    constructor(arg:number=next()) { this.arg=arg; }
    assign(extra?:string) {
        const holder:{x?:string} = {};
        holder.x = extra;
        return extra===undefined && ('x' in holder);
    }
}
function checkOmitted(a?:string, b?:string) {
    const short:number|undefined = a && 1;
    const holder:{x?:string; y?:number} = {};
    holder.x = a;
    holder.y = short;
    return a===b && short===undefined && ('x' in holder) && ('y' in holder);
}
class Pair<T> {
    z:T; a:T;
    constructor(z:T,a:T) { this.z=z; this.a=a; }
    get(key:string) { return this.z; }
}
function firstValue(x) { return x.get("first"); }
class Rest {
    field:number=next();
    first:number;
    last:number;
    constructor(...values:number[]) { this.first=values[0]; this.last=values[1]; }
}
class Fields {
    first = this.keys();
    second = this.keys();
    constructor() { this.later = 17; }
    keys() { return Object.keys(this).join(","); }
}
class PartialCounter {
    value:number;
    before:number;
    constructor(initialize:boolean) {
        this.before = this.next();
        if (initialize) this.value = 0;
    }
    next():number { return this.value + 1; }
}
export function partialCounter(flag:number) {
    const counter = new PartialCounter(flag > 0);
    if (!Number.isNaN(counter.before)) return -1;
    const next = counter.next();
    return Number.isNaN(next) ? 0 : next;
}
const Item = class {
    value: number;
    constructor(value: number) { this.value = value; }
};
const Alias = Item;
function makeItem(value: number) { return new Alias(value); }
export function constructorOrder() {
    if (makeItem(42).value !== 42 || typeof Alias !== "function" || Item !== Alias) return 14;
    const fields = new Fields();
    if (fields.first !== "" || fields.second !== "first" || fields.keys() !== "first,second,later") return 13;
    step=0;
    const pair=new Pair(next(),next());
    if(pair.z!==1 || pair.a!==2 || Object.keys(pair).join(',')!=='z,a')return 11;
    const table=new Map<string,number>(); table.set("first", 7);
    if(firstValue(table)!==7 || firstValue(new Pair("s","t"))!=="s")return 12;
    step=0;
    const explicit=new Counter(next());
    if(explicit.field!==2 || explicit.arg!==1 || step!==2)return 1;
    if(Object.keys(explicit).join(',')!=='optional,uninitialized,initialized,callback,field,arg')return 6;
    if(explicit.optional!==undefined || !explicit.assign())return 7;
    if(explicit.uninitialized!==undefined)return 8;
    if(explicit.initialized!==9)return 9;
    const callbacks:unknown[]=[];
    callbacks.push(explicit.callback);
    if(callbacks.length!==1 || callbacks[0]!==undefined)return 15;
    if(!checkOmitted())return 10;
    step=0;
    const omitted=new Counter();
    if(omitted.field!==1 || omitted.arg!==2 || step!==2)return 2;
    step=0;
    const missing:number|undefined=undefined;
    const defaulted=new Counter(missing);
    if(defaulted.field!==1 || defaulted.arg!==2 || step!==2)return 3;
    step=0;
    const rest=new Rest(next(),next());
    if(rest.first!==1 || rest.last!==2 || rest.field!==3 || step!==3)return 4;
    step=0;
    const excess=new Counter(next(),next());
    if(excess.arg!==1 || excess.field!==3 || step!==3)return 5;
    return 0;
}

function fail():number { throw new Error("argument"); }
class Implicit { field:number=next(); }
export function implicitConstructor() {
    step=0;
    const counter=new Implicit(next(),next());
    if(counter.field!==3 || step!==3)return 1;
    step=0;
    try { new Implicit(fail()); } catch(error) { return step; }
    return 2;
}

class Box<T> {
    field:number=next();
    value:T;
    items:T[];
    extra?:string;
    constructor(value:T, items:T[]=[], extra?:string) { this.value=value; this.items=items; this.extra=extra; }
    count():number {
        let total = 0;
        for (let i = 0; i < this.items.length; i++) {
            const item = this.items[i];
            if (item !== undefined) total += 1;
        }
        return total;
    }
}
export function genericConstruction() {
    step=0;
    const explicit:Box<number>=new Box<number>(next(), [10, 20]);
    if(explicit.value!==1 || explicit.field!==2 || step!==2 || explicit.count()!==2 || explicit.extra!==undefined || !('extra' in explicit))return 1;
    step=0;
    const contextual:Box<number>=new Box(next());
    if(contextual.value!==1 || contextual.field!==2 || step!==2 || contextual.count()!==0)return 2;
    step=0;
    const inferred:number=new Box(next()).value;
    if(inferred!==1 || step!==2)return 3;
    const empty:Box<string[]>=new Box([], [["a"], ["b", "c"]]);
    const typed:Box<string[]>=new Box<string[]>([]);
    if(empty.value.length!==0 || empty.count()!==2 || typed.value.length!==0 || typed.count()!==0)return 4;
    return 0;
}

class Series {
    items:number[];
    factor:number;
    constructor(items:number[], factor:number) { this.items=items; this.factor=factor; }
    scale(x:number):number { return x * this.factor; }
    sum():number {
        let total = 0;
        for (let i = 0; i < this.items.length; i++) {
            total += this.scale(this.items[i]);
        }
        return total;
    }
    swapAndSum(replacement:number[]):number {
        let total = 0;
        for (let i = 0; i < this.items.length; i++) {
            total += this.items[i];
            this.items = replacement;
        }
        return total;
    }
}
let retainedSeries:Series|null = null;
export function loopHoisting() {
    const series = new Series([1, 2, 4], 3);
    retainedSeries = series;
    if (retainedSeries.sum() !== 21) return 1;
    if (retainedSeries.swapAndSum([10, 20, 30, 40]) !== 91) return 2;
    return 0;
}

class Accumulate {
    sum:number;
    constructor(n:number, tick) {
        try {
            this.sum=tick();
            if (n===0) return;
            this.sum+=new Accumulate(n-1, tick).sum;
        } finally { this.sum+=10; }
    }
}
export function recursiveConstructor() {
    let count=0;
    const total=new Accumulate(2, ()=>++count).sum;
    return total+count;
}

class Nested {
    count:number;
    constructor(count:number=1) { this.count=count; }
    add(n:number=this.count) { return this.count+n; }
    static identity(n:number) { return n; }
    descend(n:number):number { return n === 0 ? this.count : 1 + this.descend(n-1); }
    get value() { return this.count; }
    set value(n:number) { this.count=n; }
}
export function finiteNesting() {
    const counter=new Nested(new Nested().count);
    step=0;
    if(counter.descend(3,next())!==4 || step!==1 || new Nested(2).descend(3)!==5) return -1;
    const another=new Nested(counter.add(counter.add(1)));
    counter.value=another.value;
    return Nested.identity(Nested.identity(counter.add()));
}
"#,
        &[
            ("constructorOrder", &[], 0.0),
            ("partialCounter", &[0.0], 0.0),
            ("partialCounter", &[1.0], 1.0),
            ("implicitConstructor", &[], 0.0),
            ("genericConstruction", &[], 0.0),
            ("loopHoisting", &[], 0.0),
            ("finiteNesting", &[], 6.0),
            ("recursiveConstructor", &[], 39.0),
        ],
    )
}

#[test]
fn inline_cleanup_uses_its_lexical_loop_and_callers_catch() -> anyhow::Result<()> {
    assert_numbers(
        r#"
let trace = 0;
class Worker {
    offset = 2;
    read(n: number): number {
        for (let outer = 0; outer < 1; outer++) {
            try {
                for (let inner = 0; inner < 1; inner++) return 99;
            } finally { trace = trace * 10 + 1; break; }
        }
        if (n === 2) throw new Error("stop");
        return this.offset + n;
    }
}
function visit(worker: Worker, n: number): number {
    try { return worker.read(n); } finally { trace = trace * 10 + 2; }
}
export function run(n: number): number {
    trace = 0;
    const worker = new Worker();
    try {
        const value = n > 2 ? visit(worker, n - 2) : [n].map(v => visit(worker, v))[0];
        trace = trace * 10 + value;
    } catch (error) {
        if (error.message !== "stop") return -1;
        trace = trace * 10 + 5;
    } finally { trace = trace * 10 + 6; }
    return trace;
}
"#,
        &[
            ("run", &[1.0], 1236.0),
            ("run", &[2.0], 1256.0),
            ("run", &[3.0], 1236.0),
            ("run", &[4.0], 1256.0),
        ],
    )
}

/// Parameter properties are not erasable TypeScript, so Node runs no oracle for them.
#[test]
fn parameter_properties_declare_and_assign_fields() {
    let mut program = Program::new(
        r#"
class Holder<T> {
    constructor(public item: T, readonly count: number = 2) {}
    unwrap() { return this.item; }
}
export function run(x: number): number {
    const holder = new Holder<number>(x);
    return holder.unwrap() * holder.count + Object.keys(holder).length;
}
"#,
    );
    assert_eq!(program.number("run", 20.0), 42.0);
}

#[test]
fn shared_read_respects_receiver_identity_and_own_overrides() -> anyhow::Result<()> {
    assert_numbers(
        r#"
class Base {
    values: number[] = [];
    set(n: number) { this.values.push(n); }
    read() { return this.values[0]; }
}
class Shift extends Base {
    read() { return super.read() + 10; }
}
function read(x: Base) { return x.read(); }
export function run(n: number) {
    const a = new Base(), b = new Shift(), same = a;
    same.set(n);
    b.set(1);
    const before = read(b);
    const alias: any = b;
    alias.read = () => n * 2;
    return read(a) + before + read(b);
}
"#,
        &[("run", &[7.0], 32.0)],
    )
}
