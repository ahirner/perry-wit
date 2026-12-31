//! Observable array, Map, and Set semantics compared against Node.
use crate::node_oracle::assert_numbers;
use anyhow::Context;

#[test]
fn structured_clone_shares_storage_only_within_the_copy() -> anyhow::Result<()> {
    assert_numbers(
        r#"
export function run(flag: number): number {
    const source: {x: number} | Date = flag ? {x: 1} : new Date(0);
    if (source instanceof Date) return 0;
    const copy = structuredClone(source);
    copy.x = 7;
    return source.x;
}

export function shared(): number {
    const leaf = {x: 1};
    const copy = structuredClone({a: leaf, b: leaf});
    copy.a.x = 7;
    return leaf.x * 10 + copy.b.x;
}

export function views(): number {
    const buffer = new ArrayBuffer(16);
    const words = new Uint16Array(buffer, 4, 2);
    const view = new DataView(buffer, 4, 4);
    words[0] = 23;
    const direct = structuredClone(words);
    const copy = structuredClone({buffer, words, view});
    if (copy.buffer === buffer || copy.buffer !== copy.words.buffer || copy.buffer !== copy.view.buffer) return 1;
    if (direct.byteOffset !== 4 || direct.buffer.byteLength !== 16 || direct.length !== 2) return 2;
    if (copy.words.byteOffset !== 4 || copy.view.byteOffset !== 4 || copy.view.byteLength !== 4) return 3;
    copy.words[0] = 7;
    return words[0] === 23 && direct[0] === 23 && copy.view.getUint16(0, true) === 7 ? 0 : 4;
}

export function builtins(): number {
    const cause = {n: 5};
    const error: any = new Error("x", {cause});
    error.code = 7;
    const copy = structuredClone({error, cause, pattern: /a/g});
    if (copy.error.cause !== copy.cause || copy.cause === cause || "code" in copy.error) return -1;
    if (Object.keys(copy.error).length !== 0) return -2;
    copy.pattern.test("ba");
    return copy.pattern.lastIndex;
}

export function transfer(): number {
    const buffer = new ArrayBuffer(4);
    const bytes = new Uint8Array(buffer);
    bytes[0] = 9;
    try { structuredClone({bad: Symbol()}, {transfer: [buffer]}); }
    catch (e: any) { if (e.name !== "DataCloneError" || buffer.byteLength !== 4) return -1; }
    const copy = structuredClone({buffer, bytes}, {transfer: [buffer]});
    if (buffer.byteLength !== 0 || bytes.length !== 0) return -2;
    return copy.buffer === copy.bytes.buffer ? copy.bytes[0] : -3;
}

export function invalid(): number {
    try { structuredClone({x: Symbol()}); }
    catch (e: any) { return e.name === "DataCloneError" ? 1 : 0; }
    return -1;
}
"#,
        &[
            ("run", &[1.], 1.),
            ("run", &[0.], 0.),
            ("shared", &[], 17.),
            ("views", &[], 0.),
            ("builtins", &[], 2.),
            ("transfer", &[], 9.),
            ("invalid", &[], 1.),
        ],
    )
}

#[test]
fn handler_lookup_precedes_arguments_and_delegation_saves_only_next() -> anyhow::Result<()> {
    assert_numbers(
        include_str!("../fixtures/observations/delegation.ts"),
        &[("run", &[1.], 52.), ("run", &[0.], 3.)],
    )
}

#[test]
fn generator_callback_yields_through_its_declared_type() -> anyhow::Result<()> {
    assert_numbers(
        r#"
function* values(n: number): Generator<number, void, undefined> { yield n; yield n + 1; }
function* forward(input: number) {
    for (const n of values(input)) {
        const row = { n };
        yield row;
        yield {n: row.n + 1};
    }
}
function* unpack(input: number): Generator<number, void, undefined> {
    const offsets = [input];
    for (const {n} of forward(input)) yield [n].map(value => value + offsets[0])[0];
}
function* countdown(input: number) {
    for (const n of values(input)) {
        const walk = function* (i: number): Generator<number> {
            if (i > 0) { yield n; yield* walk(i - 1); }
        };
        yield* walk(2);
    }
}
function* paths(path: (string | number)[]): Generator<number> {
    if (path.length > 1) return;
    for (let i = 0; i < 2; i++) {
        const next = [...path, i];
        yield next.length;
        yield* paths(next);
    }
}
export function depth() {
    let total = 0;
    for (const n of paths([])) total += n;
    return total;
}
function sum(input: number, make: (n: number) => Generator<number, void, undefined>) {
    let total = 0;
    for (const n of make(input)) total += n;
    return total;
}
export function forwarded(install: number) {
    const cursor = [1, 2].values();
    function* relay() {
        return yield* {
            [Symbol.iterator]() { return this; },
            next() { return cursor.next(); },
            throw(value: number) { return cursor.throw(value); }
        };
    }
    const outer = relay();
    if (outer.next().value !== 1) return -1;
    if (install) {
        cursor.throw = function(value) { return { done: true, value: this === cursor ? value : -2 }; };
    }
    try { return Number(outer.throw(7).value); }
    catch (e) { return e instanceof TypeError ? Number(cursor.next().value) : -3; }
}
export function delegated() {
    let closed = 0;
    const step = { done: false, value: 7 };
    const source = {
        [Symbol.iterator]() { return this; },
        next() { return step; },
        return() { closed++; return { done: true }; }
    };
    function* sequence() { yield* [1]; yield* source; }
    const it = sequence();
    if (it.next().value !== 1 || it.next() !== step) return -1;
    try { it.throw(0); return -2; }
    catch (e) { return e instanceof TypeError ? closed : -3; }
}

class Brand {
    #token;
    static *check() { return #token in (yield 1); }
}
export function checkBrand() {
    const iterator = Brand.check();
    const first = iterator.next();
    const last = iterator.next(new Brand());
    return !first.done && first.value === 1 && last.done && last.value ? 1 : 0;
}

export function storage() {
    const row = [1], failure = [2];
    function* feed() {
        yield* [{row}];
        throw failure;
    }
    const iterator = feed();
    iterator.next().value.row[0] = undefined;
    try {
        for (const unexpected of iterator) return -1;
        return -2;
    } catch (error) {
        error[0] = undefined;
        return row[0] === undefined && failure[0] === undefined ? 1 : 0;
    }
}

export function captured() {
    function* sequence() {
        let value: any;
        yield value;
        value = null;
        yield value;
        value = 2;
        yield value;
    }
    const it: any = sequence();
    const next = it.next;
    try { next.call(Object.create(it)); return -1; }
    catch (error) { if (!(error instanceof TypeError)) return -2; }
    if (it.next().value !== undefined) return -3;
    for (let i = 0; i < 16; i++) it["field" + i] = i;
    delete it.field4;
    Object.freeze(it);
    return next.call(it).value === null && it.next().value === 2 && it.field12 === 12 ? 1 : 0;
}

export function pattern() {
    let closed = 0;
    function* pair() {
        try { yield 1; yield 2; }
        finally { closed++; }
    }
    const [a] = pair();
    let b;
    [b] = pair();
    return a === 1 && b === a ? closed : 0;
}

export function parameters(n: number) {
    let calls = 0;
    function* take([head = ++calls, ...rest]) { calls += 10; yield head; yield rest[0]; }
    const iter = take([undefined, n]);
    if (calls !== 1) return -1;
    if (iter.next().value !== 1 || iter.next().value !== n) return -2;
    try { take(null); return -3; }
    catch (e) { if (!(e instanceof TypeError)) return -4; }
    function* nested({w: {x} = undefined}) { yield x; }
    try { nested({}); return -5; }
    catch (e) { if (!(e instanceof TypeError)) return -6; }
    function* early(head = tail, tail = 2) { yield head; }
    try { early(); return -7; }
    catch (e) { if (!(e instanceof ReferenceError)) return -8; }
    function* delayed(head = () => tail, tail = n) { yield head(); }
    return delayed().next().value === n ? calls : -9;
}
export function run(n: number) { return sum(n, x => unpack(x)); }
export function recursive(n: number): number { return sum(n, x => countdown(x)); }
"#,
        &[
            ("run", &[7.0], 60.0),
            ("recursive", &[7.0], 30.0),
            ("depth", &[], 10.0),
            ("parameters", &[7.0], 11.0),
            ("forwarded", &[0.0], 2.0),
            ("forwarded", &[1.0], 7.0),
            ("delegated", &[], 1.0),
            ("checkBrand", &[], 1.0),
            ("storage", &[], 1.0),
            ("pattern", &[], 2.0),
            ("captured", &[], 1.0),
        ],
    )
}

#[test]
fn fresh_array_elements_use_the_declared_tuple_or_record() -> anyhow::Result<()> {
    assert_numbers(
        r#"
interface Change { kind: 'created' | 'updated'; previous: string | null }
function encode(query: Array<[string, string]>) {
    return query.map(([key, value]) => key + '=' + value).join('&');
}
interface Write { label: string; exists: boolean }
export function run() {
    const query: Array<[string, string]> = [];
    query.push(['since', '0001-01-01']);
    const changes: Change[] = [];
    changes.push({ kind: 'created', previous: null });
    const saved = new Map<string, Write>();
    saved.set('a', { label: 'old', exists: true });
    const history: { label: string; previous: boolean | null }[] = [];
    for (const label of ['a', 'b']) {
        const previous = saved.get(label)?.exists ?? null;
        history.push({ label, previous });
    }
    if (history[0].previous !== true || history[1].previous !== null) return 5;
    const writes: Write[] = ['a', 'b'].map(label => ({ label, exists: label === 'a' }));
    if (encode([['limit', '5'], ...query]) !== 'limit=5&since=0001-01-01') return 1;
    if (changes.map(change => change.kind + ':' + (change.previous ?? '-')).join(',') !== 'created:-') return 2;
    return writes.map(write => write.label).join(',') === 'a,b' ? 3 : 4;
}
"#,
        &[("run", &[], 3.0)],
    )
}

#[test]
fn typed_record_fields_constrain_empty_arrays_through_aliases() -> anyhow::Result<()> {
    assert_numbers(
        r#"
interface Field { value: number; }
interface Row { data: { base: number; fields: Field[] }; }
export function nullable() {
    const saved: Field = { value: 7 };
    const source: Field[] = [saved];
    const view: { value: number | null }[] = source;
    view[0].value = null;
    return saved === view[0] && saved.value === null && source[0].value === null ? 1 : 0;
}
function set(row: Row, value: number) { row.data.fields.push({value}); }
function put(rows: {list: number[]}[], list: number[]) { rows.push({list}); }
function write(target: any[][], data: any) { target[0] = data; }
export function indexed(key: number) {
    const groups: Record<number, any[][]> = {};
    if (!groups[key]) groups[key] = [];
    const path = JSON.parse('[1, 2]');
    write(groups[key], path);
    groups[key].push(path.slice(1));
    return groups[key].length;
}
export function stored() {
    const a = [1], b = [2];
    const left: {list: number[]}[] = [], right: {list: number[]}[] = [];
    put(right, b);
    put(left, a);
    const lists: number[][] = [left[0].list, right[0].list];
    const first: (number | undefined)[] = lists[0];
    first[0] = undefined;
    return a[0] === undefined && left[0].list[0] === undefined
        && b[0] === 2 && right[0].list[0] === 2 ? 1 : 0;
}
export function run(value: number) {
    const row = {data: {fields: [], base: 1}};
    const rows: Row[] = [];
    rows.push(row);
    set(rows[0], value);
    return row.data.fields[0].value + row.data.base;
}
"#,
        &[
            ("run", &[19.0], 20.0),
            ("stored", &[], 1.0),
            ("nullable", &[], 1.0),
            ("indexed", &[2.0], 2.0),
        ],
    )
}

#[test]
fn annotated_constructor_preserves_mapped_array_elements() -> anyhow::Result<()> {
    assert_numbers(
        r#"
class View {
    readonly data: number[];
    constructor(data: number[], label?: string) { this.data = data; }
    at(index = 0) { return this.data[index]; }
}
class Forwarded extends View {
    constructor(data: number[]) { super([...data, 1]); }
}
class RestView extends View {
    constructor(...args: [number[], string]) { super(...args); }
}
function forward(...args: [number[], string]) { return read(...args); }
function read(data: number[], tag: string) { return tag === "function" ? data[0] : -1; }
class Reader {
    readonly view: View;
    constructor(text: string, offset: number) {
        this.view = new View([text].map(ch => ch.codePointAt(offset) as number));
    }
}
export function run(offset: number) {
    const exact = new View([42]);
    const mapped = new Reader("A", offset).view;
    const nulls = [1].map(() => null as unknown as number);
    const missing = [1].map(() => undefined as unknown as number);
    if (new View(nulls).at() !== null || new View(missing).at() !== undefined) return -100;
    if (forward(nulls, "function") !== null || forward(missing, "function") !== undefined) return -104;
    const data = ["A"].map(s => s.codePointAt(offset) as number);
    if (new Forwarded(data).at() !== mapped.at()) return -101;
    if (new RestView(data, "view").at() !== mapped.at()) return -102;
    if (forward(data, "function") !== mapped.at()) return -103;
    return Number(exact.at()) + Number(mapped.at() ?? -1);
}
"#,
        &[("run", &[0.0], 107.0), ("run", &[1.0], 41.0)],
    )
}

#[test]
fn iterator_prototypes_preserve_their_receiver_brand() -> anyhow::Result<()> {
    assert_numbers(
        r#"
function tag(value: any) { return Object.prototype.toString.call(value); }
export function iteratorBrands() {
  const map: any = new Map<number, number>().entries();
  const set: any = new Set<number>().keys();
  const array: any = [1].values();
  if (tag(map) !== "[object Map Iterator]" || tag(set) !== "[object Set Iterator]" || tag(array) !== "[object Array Iterator]") return 1;
  if (map[Symbol.toStringTag] !== "Map Iterator" || set[Symbol.toStringTag] !== "Set Iterator" || array[Symbol.toStringTag] !== "Array Iterator") return 2;
  if (Object.getPrototypeOf(map) === Object.getPrototypeOf(set)) return 3;
  map.next();
  if (tag(map) !== "[object Map Iterator]") return 4;
  const next = Object.getPrototypeOf(map).next;
  try { Reflect.apply(next, set, []); return 5; } catch (e) { if (!(e instanceof TypeError)) return 6; }
  const imitation = { [Symbol.toStringTag]: "Map Iterator" };
  try { Reflect.apply(next, imitation, []); return 7; } catch (e) { if (!(e instanceof TypeError)) return 8; }
  const source = new Set<number>([8]);
  const boxed: any = Reflect.apply(Object.getPrototypeOf(source).entries, source, []);
  const advance = boxed.next;
  Object.setPrototypeOf(boxed, null);
  if (tag(boxed) !== "[object Object]" || boxed[Symbol.toStringTag] !== undefined) return 9;
  if (Reflect.apply(advance, boxed, []).value[0] !== 8) return 10;
  return 0;
}

export function changeParent(): number {
  const values = [1];
  const alias: any = values;
  const parent = { [Symbol.iterator]() { return [7].values(); }, pop() { return 9; } };
  alias.__proto__ = parent;
  if (Object.hasOwn(values, "__proto__") || values.pop() !== 9) return 1;
  let seen = 0;
  for (const n of values) seen = n;
  if (seen !== 7) return 2;
  Object.setPrototypeOf(alias, null);
  try { for (const n of values) return 4; } catch { return 0; }
  return 3;
}

export function borrowedMethod(): number {
  class Bytes extends Uint8Array {
    fill(n: number) { return Uint8Array.prototype.fill.call(this, n + 1); }
  }
  const bytes: Uint8Array = new Bytes(2);
  if (bytes.fill(6) !== bytes || bytes[0] !== 7) return 1;
  Object.setPrototypeOf(bytes, null);
  const filled = Uint8Array.prototype.fill.call(bytes, 9);
  return filled === bytes && bytes[0] === 9 ? 0 : 2;
}

export function changeView() {
  const source = new Set([8, 9]);
  let current = source.values();
  const saved = current;
  if (current.next().value !== 8) return 1;
  current = source.entries();
  const pair = current.next().value;
  if (pair[0] !== 8 || pair[1] !== 8) return 2;
  current = source.keys();
  return current.next().value === 8 && saved.next().value === 9 ? 0 : 3;
}
"#,
        &[
            ("iteratorBrands", &[], 0.0),
            ("changeView", &[], 0.0),
            ("changeParent", &[], 0.0),
            ("borrowedMethod", &[], 0.0),
        ],
    )
}

#[test]
fn collections_preserve_evaluation_order_and_key_semantics() -> anyhow::Result<()> {
    perry_wit::compile_core(
        "function unused(): number { return new Map<string, boolean>().size + new Set<string>().size; }",
        "unspecialized-collections.ts",
    )?;
    assert_numbers(
        "export function run():number { const row={value:1,extra:2}; const mixed:(number|{value:number})[]=[row]; (mixed[0] as {value:number}).value=7; return row.value; }",
        &[("run", &[], 7.0)],
    )?;
    assert_numbers(
        r#"
function append(a:number[], value:number, result:number) {a.push(value);return result;}
function shorten(a:number[]) {a.pop();return -2;}
function missingEnd(a:number[]):number|undefined {a.push(4);return undefined;}
export function argumentOrder() {
 const sliced:number[]=[1,2];
 const alias=sliced;
 const copy=sliced.slice(append(alias,3,-2),append(alias,4,4));
 if(copy.join(',')!=='3,4' || sliced.join(',')!=='1,2,3,4' || copy===alias)return 1;
 const shrinking:number[]=[1,2,3];
 if(shrinking.slice(shorten(shrinking)).join(',')!=='1,2')return 2;
 const optional:number[]=[1,2,3];
 if(optional.slice(-2,missingEnd(optional)).join(',')!=='3,4')return 3;
 const left:number[]=[1,2];
 let forward='';
 const total=left.reduce((acc,n,i,a)=>{
   forward+=String(i)+':'+String(n)+';';
   if(i===0)a.push(4);
   return acc+n;
 },append(left,3,10));
 if(total!==16 || forward!=='0:1;1:2;2:3;' || left.length!==4)return 4;
 const right:number[]=[1,2];
 let reverse='';
 const reverseTotal=right.reduceRight((acc,n,i,a)=>{
   reverse+=String(i)+':'+String(n)+';';
   if(i===2)a.push(4);
   return acc+n;
 },append(right,3,10));
 if(reverseTotal!==16 || reverse!=='2:3;1:2;0:1;' || right.length!==4)return 5;
 const empty:number[]=[];
 if(empty.reduce((acc,n)=>acc+n,append(empty,7,1))!==8)return 6;
 const extra=left.length;
 const collect=(acc:number[],n:number)=>{acc.push(n+extra);return acc;};
 if([1,2].reduce(collect,[]).join(',')!=='5,6')return 7;
 return 0;
}

interface RankedItem { rank:number; label:string }
export function sortUndefined() {
 const dense:(number|undefined)[]=[undefined,3,undefined,1];
 const alias=dense;
 let calls=0;
 const sorted=dense.sort((a,b)=>{
   if(a===undefined || b===undefined)throw new Error('undefined comparator argument');
   calls++;
   return a-b;
 });
 if(sorted!==alias || calls!==1 || dense[0]!==1 || dense[1]!==3 ||
dense[2]!==undefined || dense[3]!==undefined)return 1;
 const original:(number|undefined)[]=[undefined,3,undefined,1];
 calls=0;
 const copied=original.toSorted((a,b)=>{
   if(a===undefined || b===undefined)throw new Error('undefined comparator argument');
   calls++;
   return a-b;
 });
 if(copied===original || calls!==1 || original[0]!==undefined || original[1]!==3 ||
copied[0]!==1 || copied[1]!==3 || copied[2]!==undefined || copied[3]!==undefined)return 2;
 const words:(string|undefined)[]=[undefined,'z','a',undefined];
 if(words.sort().join(',')!=='a,z,,')return 3;
 const nullable:(number|null|undefined)[]=[undefined,null,2,1];
 let sawNull=false;
 nullable.sort((a,b)=>{
   if(a===undefined || b===undefined)throw new Error('undefined nullable argument');
   if(a===null || b===null)sawNull=true;
   return (a===null ? -1 : a)-(b===null ? -1 : b);
 });
 if(!sawNull || nullable[0]!==null || nullable[1]!==1 || nullable[2]!==2 ||
nullable[3]!==undefined)return 4;
 const first:RankedItem={rank:1,label:'a'};
 const second:RankedItem={rank:1,label:'b'};
 const items:(RankedItem|undefined)[]=[undefined,first,second];
 const stable=items.toSorted((a,b)=>{
   if(a===undefined || b===undefined)throw new Error('undefined object');
   return a.rank-b.rank;
 });
 if(stable[0]!==first || stable[1]!==second || items[1]!==first)return 5;
 const absent:(number|undefined)[]=[undefined,undefined];
 absent.sort((a,b)=>{
   if(a===undefined || b===undefined)throw new Error('unreachable comparator');
   return a-b;
 });
 return 0;
}

function mixed(flag) {
 const bytes = new Uint8Array([5]);
 let storage;
 if (flag) storage = bytes;
 else storage = { marker: 1 };
 return storage === bytes;
}
export function weakKeys() {
 if (!mixed(true) || mixed(false)) return 9;
 const map = new WeakMap();
 const set = new WeakSet();
 const a = { id: 1 }, b = { id: 1 };
 const symbol = Symbol("key");
 map.set(a, a).set(symbol, undefined);
 set.add(b).add(symbol);
 if (map.get(a) !== a || map.has(b) || !map.has(symbol) || !set.has(b) || set.has(a)) return 1;
 if (!map.delete(symbol) || map.delete(symbol) || set.delete(1)) return 2;
 try { map.set(Symbol.for("key"), 1); return 3; } catch (e) { if (!(e instanceof TypeError)) return 4; }
 const initial = new WeakMap<object, {id:number}>([[a,b]]);
 if (initial.get(a) !== b || initial.has(b)) return 5;
 const seen = a && new WeakSet([Object.prototype, Error.prototype, a]);
 if (!seen.has(Object.prototype) || !seen.has(Error.prototype) || !seen.has(a) || seen.has(b)) return 6;
 try { new WeakSet([a,1]); return 7; } catch (e) { if (!(e instanceof TypeError)) return 8; }
 return 0;
}
export function canonicalKeys() {
 const dynamic = new Map();
 const object = {value:1};
 dynamic.set(object, 1);
 dynamic.set(NaN, "value");
 dynamic.set(-0, true);
 if (dynamic.get(object) !== 1 || dynamic.has({value:1}) || dynamic.get(NaN) !== "value" || dynamic.get(0) !== true) return 10;
 const map=new Map<number,number>([[-0,1],[2,2]]);
 map.set(-0,3);
 let trace='';
 map.forEach((value,key,receiver)=>{if(receiver!==map)throw new Error('map receiver');trace+=String(1/key)+':'+String(value)+';';});
 if(map.size!==2 || trace!=='Infinity:3;0.5:2;')return 1;
 const updates=new Map<number,number>([[0,1]]);
 updates.set(-0,2);
 for(const key of updates.keys())if(1/key!==Infinity)return 2;
 updates.delete(-0);
 updates.set(-0,4);
 for(const [key,value] of updates)if(1/key!==Infinity || value!==4)return 3;
 const set=new Set<number>([-0,2]);
 set.add(-0);
 trace='';
 set.forEach((value,key,receiver)=>{if(receiver!==set)throw new Error('set receiver');trace+=String(1/value)+':'+String(1/key)+';';});
 if(set.size!==2 || trace!=='Infinity:Infinity;0.5:0.5;')return 4;
 const inserted=new Set<number>();
 inserted.add(-0);
 for(const key of inserted.values())if(1/key!==Infinity)return 5;
 const optional=new Map<number|null|undefined,number>([[-0,1],[null,2],[undefined,3]]);
 if(optional.size!==3 || optional.get(null)!==2 || optional.get(undefined)!==3)return 6;
 for(const key of optional.keys())if(key!==null && key!==undefined && 1/key!==Infinity)return 7;
 const mixed=new Map<number|string,number>([[-0,1],['0',2]]);
 if(mixed.size!==2 || mixed.get('0')!==2)return 8;
 for(const key of mixed.keys())if(typeof key==='number' && 1/key!==Infinity)return 9;
 const numbers=new Set<number>([NaN,NaN,-0,0]);
 if(numbers.size!==2 || !numbers.has(NaN) || !numbers.has(-0))return 10;
 for(const [a,b] of inserted.entries())if(1/a!==Infinity || 1/b!==Infinity)return 11;
 if(Array.from(updates.values()).join(',')!=='4')return 12;
 let calls=0;
 const absent=(nullValue:boolean):null|undefined=>{calls++;return nullValue?null:undefined;};
 const values=new Map<number,string|null|undefined>();
 values.set(0,'first');values.set(1,undefined);values.set(2,null);
 if(!values.has(1) || values.get(1)!==undefined || values.get(2)!==null)return 13;
 values.set(0,absent(true));values.set(2,absent(false));
 if(values.get(0)!==null || values.get(2)!==undefined || calls!==2 || values.size!==3)return 14;
 return 0;
}

function grow(set:Set<number>, other:Set<number>) {set.add(4);return other;}
export function intersectionOrder() {
 const receiver=new Set<number>([3,1,2]);
 const smaller=new Set<number>([2,3]);
 if(Array.from(receiver.intersection(smaller)).join(',')!=='2,3')return 1;
 const larger=new Set<number>([2,3,4,1]);
 if(Array.from(receiver.intersection(larger)).join(',')!=='3,1,2')return 2;
 const equal=new Set<number>([2,1,3]);
 if(Array.from(receiver.intersection(equal)).join(',')!=='3,1,2')return 3;
 if(Array.from(receiver.intersection(grow(receiver,equal))).join(',')!=='2,1,3')return 4;
 if(Array.from(receiver).join(',')!=='3,1,2,4' || Array.from(equal).join(',')!=='2,1,3')return 5;
 equal.delete(1);
 equal.add(1);
 if(Array.from(receiver.intersection(equal)).join(',')!=='2,3,1')return 6;
 if(Array.from(receiver.difference(equal)).join(',')!=='4')return 7;
 if(Array.from(smaller.union(equal)).join(',')!=='2,3,1')return 8;
 if(Array.from(smaller.symmetricDifference(new Set<number>([3,1]))).join(',')!=='2,1')return 9;
 const typed:Set<number>=receiver.intersection(smaller);
 if(typed.size!==2 || !typed.has(2) || !typed.has(3))return 10;
 return 0;
}

interface Item { value:number }
export function liveGrouping() {
 const items:Item[]=[{value:1},{value:2}];
 const alias=items;
 let trace='';
 const groups=Map.groupBy(items,(item,index)=>{
   trace+=String(index)+':'+String(item.value)+';';
   if(index===0)alias.push({value:3});
   return index%2===0 ? -0 : 1;
 });
 if(trace!=='0:1;1:2;2:3;' || groups.size!==2)return 1;
 const zero=groups.get(0);
 if(zero===undefined || zero.length!==2 || zero[0]!==items[0] || zero[1]!==items[2])return 2;
 zero[0].value=9;
 if(alias[0].value!==9)return 3;
 trace='';
 for(const key of groups.keys())trace+=String(1/key)+';';
 if(trace!=='Infinity;1;')return 4;
 const shrinking:number[]=[1,2,3];
 let visits=0;
 const short=Map.groupBy(shrinking,(value,index)=>{
   visits++;
   if(index===0)shrinking.pop();
   return 0;
 });
 const group=short.get(0);
 if(visits!==2 || group===undefined || group.join(',')!=='1,2')return 5;
 const optional:(number|undefined)[]=[undefined,1];
 visits=0;
 const absent=Map.groupBy(optional,(value,index)=>{visits++;return value===undefined ? 0 : 1;});
 const missing=absent.get(0);
 if(visits!==2 || missing===undefined || missing.length!==1 || missing[0]!==undefined)return 6;
 const empty:number[]=[];
 if(Map.groupBy(empty,(value,index)=>{throw new Error('empty callback');return 0;}).size!==0)return 7;
 const numbers=new Set<number>([10,20,30]);
 numbers.delete(10);
 trace='';
 Map.groupBy(numbers,(value,index)=>{trace+=String(index)+':'+String(value)+';';return 0;});
 if(trace!=='0:20;1:30;')return 8;
 const parity=Map.groupBy([1,2,3],(value)=>value%2===0 ? 'even' : 'odd');
 const odd=parity.get('odd');
 const even=parity.get('even');
 if(parity.size!==2 || odd===undefined || even===undefined)return 9;
 if(odd.join(',')!=='1,3' || even.join(',')!=='2')return 10;
 return 0;
}

export function deletedLists() {
 const lists=new Map<string,number[]>();
 for(let i=0;i<100;i++)lists.set(String(i),[i]);
 const kept=lists.get('99');
 for(let i=0;i<80;i++)if(!lists.delete(String(i)))return 1;
 if(lists.size!==20 || lists.has('3') || kept===undefined)return 2;
 kept.push(7);
 if(lists.get('99')!==kept || lists.get('99')?.length!==2)return 3;
 if([...lists.keys()][0]!=='80' || lists.delete('0'))return 4;
 const groups=Map.groupBy([1,2,3],(value)=>value%2===0);
 if(!groups.delete(true) || groups.size!==1 || groups.get(false)?.length!==2)return 5;
 return 0;
}

export function unknownAbsence() {
 const values=new Map<string,unknown>();
 values.set('undefined',undefined);
 values.set('null',null);
 if(values.size!==2 || !values.has('undefined') || values.has('missing'))return 1;
 if(values.get('undefined')!==undefined || values.get('null')!==null)return 2;
 let trace='';
 values.forEach((value,key)=>{trace+=key+':'+String(value)+';';});
 if(trace!=='undefined:undefined;null:null;')return 3;
 const record:{value:unknown}={value:undefined};
 const array:unknown[]=[undefined,null];
 if(record.value!==undefined || array[0]!==undefined || array[1]!==null)return 4;
 return 0;
}

export function tupleCallbacks() {
 const pairs:[string,number][]=[['a',1],['b',2]];
 const found=pairs.find(([key])=>key==='b');
 if(found===undefined || found[1]!==2)return 1;
 if(pairs.findIndex(([key,value])=>key==='b' && value===2)!==1)return 2;
 if(pairs.find(([key])=>key==='missing')!==undefined)return 3;
 const optional:[string,number|undefined][]=[['a',undefined],['b',0]];
 if(optional.map(([key,value=7])=>key+String(value)).join(',')!=='a7,b0')return 4;
 return 0;
}

function mixedPrimitive(flag:number) {
 if(flag>0)return '雪';
 return 2;
}
export function mixedValues(size:number) {
 const row:Item=JSON.parse('{"value":7,"extra":{"keep":"雪"}}');
 const values:(number|string|boolean|Item|null|undefined)[]=[];
 const alias=values;
 for(let i=0;i<size;i++)alias.push(i);
 values.push(row,'x',true,null,undefined,NaN,-0);
 const held=values[size];
 row.value=11;
 if(held!==row || held.value!==11)return 1;
 held.value=13;
 if(row.value!==13 || values.indexOf(row)!==size || !values.includes(row))return 2;
 const sum=mixedPrimitive(size)+1;
 if(size>0 && sum!=='雪1')return 3;
 if(size===0 && sum!==3)return 3;
 if(values[size+1]+true!=='xtrue' || values[size+2]+'!'!=='true!')return 4;
 if(values[size+2]+2!==3 || values[size+3]+2!==2)return 5;
 if(values[size+4]===null || values[size+3]===undefined)return 6;
 if(values[size+5]===values[size+5] || !values.includes(NaN))return 7;
 if(!Object.is(values[size+6],-0) || Object.is(values[size+6],0))return 8;
 const copied=values.slice();
 values[size]=99;
 if(copied[size]!==row || JSON.stringify(copied[size])!=='{"value":13,"extra":{"keep":"雪"}}')return 9;
 let count=0;
 for(let i=0;i<copied.length;i++){
   const value=copied[i];
   if(typeof value==='number')count++;
   if(typeof value==='string' && value.length===0)return 10;
 }
 if(count!==size+2)return 11;
 const nullable=values[size+3];
 if(typeof nullable==='object' && nullable!==null)return 12;
 const tagged:(number|{tag:string;value:number})[]=[{tag:'number',value:5}];
 const taggedValue=tagged[0];
 if(taggedValue.tag==='number' && taggedValue.value!==5)return 13;
 const numbers=[3];
 values.push(numbers[0],numbers[9]);
 if(values[values.length-2]!==3 || values[values.length-1]!==undefined)return 14;

 return 0;
}

const delayed:any={};
function installTags() { delayed['field_'+1]=JSON.parse('{"tags":["ok"]}'); }
export function lateDictionaryWrite() {
 installTags();
 return +delayed['field_'+1].tags.push(2);
}

export function dictionaryKeysAfterIteration(): number {
 const rows:Record<string,number[]>={};
 for(var key of [] as string[]) {}
 rows[key]=[1];
 if(JSON.stringify(rows)!=='{"undefined":[1]}' || rows[key]!==rows.undefined)return 1;
 delete rows[key];
 if(rows.undefined!==undefined)return 2;
 for(var key of ['x']) {}
 rows[key]=[2];
 return rows.x[0];
}

export function dictionaryKeyPrefixes() {
 const keys=['','\0','a','a\0','a\0\0','abcdefgh','abcdefgha','abcdefghb','ABCDABCD','EFGHEFGH','é','雪','😀','abcdé雪a','abcdé雪b'];
 for(let n=1;n<12;n++)keys.push('x'.repeat(n));
 const dictionary:Record<string,number>={};
 for(let i=0;i<keys.length;i++){
   const key=('!'+keys[i]+'?').slice(1,-1);
   dictionary[key]=i+1;
 }
 dictionary['abcdefgha']=99;
 for(let i=keys.length-1;i>=0;i--){
   const key=(':'+keys[i]).slice(1);
   if(dictionary[key] !== (key==='abcdefgha' ? 99 : i+1))return 1;
 }
 if(dictionary['abcdefghc']!==undefined || dictionary['abcdé雪c']!==undefined)return 2;
 if(Object.keys(dictionary).join('|')!==keys.join('|'))return 3;
 return 0;
}

function row<T>(xs:T[]):[string,T[]] { return ['bucket',xs]; }
function readAliased(flag:boolean) {
 const values:number[]=[4,5];
 const other:(number|undefined)[]=[undefined,7];
 let selected;
 if(flag)selected=row(values);
 else selected=row(other);
 selected[1][0]=undefined;
 return selected[0]+':'+String(values[0]);
}
function mutateThroughTuple(flag:boolean, values:number[]) {
 const other:(number|undefined)[]=[undefined,7];
 const selected=flag ? row(values) : row(other);
 selected[1].push(undefined);
 return selected[0];
}
function readPlainAliased(flag:boolean) {
 const plain=[4,5];
 const other=[undefined,7,8];
 const picked=flag ? row(plain) : row(other);
 picked[1][0]=undefined;
 return String(plain[0]);
}
function readAnnotatedLeft(flag:boolean) {
 const values:number[]=[4,5];
 const other:(number|undefined)[]=[undefined,7];
 const left:[string,number[]]=row(values);
 const selected=flag ? left : row(other);
 selected[1][0]=undefined;
 return selected[0]+':'+String(values[0]);
}
function mixedTupleSize(flag:boolean) {
 const xs=flag ? [1,'x'] : ['x',1];
 xs.push(2);
 return xs.length;
}
function nestedLiteralSize(ok:boolean) {
 const xs=ok ? ['a',[1]] : ['b',[]];
 xs.push('done');
 return xs.length;
}
function identity<T>(value:T):T { return value; }
function nullableTupleSize(ok:boolean) {
 const xs=ok ? ['ok',1] : ['missing',undefined];
 xs.push('done');
 return xs.length;
}
function makeEmptyPair():[string,number[]] { return ['a',[]]; }
function tupleElemLen<T>(row:[string,T[]]) { return row[1].slice().map(x=>x).length; }
class ArrayBox {
 xs;
 constructor(xs) { this.xs=xs; }
 first() { return this.xs[0]; }
}
function deferredArrayOrUndef(flag:boolean) {
 let y;
 if(flag)y=[1,2];
 else y=undefined;
 return y===undefined ? -1 : y.length;
}
interface Finding {
 severity:string;
 stage?:string;
 message:string;
}
interface CheckResult {
 compatible:boolean;
 findings:Finding[];
}
interface AnalysisResult extends CheckResult {
 warnings:Finding[];
}
function checkFindings(flag:boolean):CheckResult {
 if(flag)return {compatible:true,findings:[]};
 return {compatible:false,findings:[{severity:'error',message:'bad'}]};
}
function collectFindings():Finding[] {
 const result:Finding[]=[];
 result.push({severity:'warning',stage:'validate',message:'ok'});
 return result;
}
function analyzeFindings(flag:boolean):AnalysisResult {
 const check=checkFindings(flag);
 if(!check.compatible)return {...check,warnings:[]};
 const warnings=collectFindings();
 return {compatible:true,findings:warnings,warnings};
}
interface GeneratorSpec {
 name:string;
 apply:()=>Generator<number>;
}
export function tupleJoinAliases() {
 if(readAliased(true)!=='bucket:undefined')return 1;
 if(readAliased(false)!=='bucket:4')return 2;
 if(readPlainAliased(true)!=='undefined' || readPlainAliased(false)!=='4')return 3;
 const forwarded:number[]=[4,5];
 if(mutateThroughTuple(true,forwarded)!=='bucket')return 4;
 if(forwarded.length!==3 || forwarded[2]!==undefined)return 5;
 const untouched:number[]=[4,5];
 if(mutateThroughTuple(false,untouched)!=='bucket')return 6;
 if(untouched.length!==2 || untouched[0]!==4)return 7;
 if(readAnnotatedLeft(true)!=='bucket:undefined' || readAnnotatedLeft(false)!=='bucket:4')return 8;
 let reassigned:any=[1,2];
 reassigned='hi';
 if(reassigned!=='hi')return 9;
 if(deferredArrayOrUndef(true)!==2 || deferredArrayOrUndef(false)!==-1)return 10;
 const nested=[{a:[1]},{a:[2]}];
 nested.push({a:[3]});
 if(nested.length!==3 || nested[2].a[0]!==3)return 11;
 if(mixedTupleSize(true)!==3 || mixedTupleSize(false)!==3)return 12;
 const specs:GeneratorSpec[]=[
   {name:'a',apply:function*(){yield 1;}},
   {name:'b',apply:function*(){yield 2;}},
 ];
 if(specs.length!==2 || specs[1].name!=='b')return 13;
 const boxes=[new ArrayBox([1]),new ArrayBox([2])];
 if(boxes.map(b=>b.first()).join(',')!=='1,2')return 14;
 if(tupleElemLen(makeEmptyPair())!==0)return 15;
 if(nullableTupleSize(true)!==3 || nullableTupleSize(false)!==3)return 16;
 if(analyzeFindings(true).findings.length!==1 || analyzeFindings(false).findings[0].severity!=='error')return 17;
 if(nestedLiteralSize(true)!==3 || nestedLiteralSize(false)!==3)return 18;
 const x=new Array<number>(1,2);
 const y:(number|undefined)[]=identity({x}).x;
 y[0]=undefined;
 if(x[0]!==undefined || y[0]!==undefined)return 19;
 const b:number[]=[2];
 const alias:(number|undefined)[]=b;
 if(new ArrayBox(b).first()!==2)return 20;
 return 0;
}
export function widenedAlias(): number {
 function id(x: number[]) { return x; }
 const values: number[] = [1];
 const wide: (number | string)[] = id(values);
 wide[0] = 5;
 return values[0];
}
"#,
        &[
            ("argumentOrder", &[], 0.0),
            ("sortUndefined", &[], 0.0),
            ("canonicalKeys", &[], 0.0),
            ("weakKeys", &[], 0.0),
            ("intersectionOrder", &[], 0.0),
            ("liveGrouping", &[], 0.0),
            ("deletedLists", &[], 0.0),
            ("unknownAbsence", &[], 0.0),
            ("tupleCallbacks", &[], 0.0),
            ("dictionaryKeyPrefixes", &[], 0.0),
            ("dictionaryKeysAfterIteration", &[], 2.0),
            ("tupleJoinAliases", &[], 0.0),
            ("lateDictionaryWrite", &[], 2.0),
            ("mixedValues", &[0.0], 0.0),
            ("mixedValues", &[129.0], 0.0),
            ("widenedAlias", &[], 5.0),
        ],
    )?;
    assert_numbers(
        r#"
const absent = new Set<string | null>([null, null]);
export function run(): number {
    return absent.size * 10 + absent.symmetricDifference(absent).size;
}
"#,
        &[("run", &[], 10.0)],
    )?;
    assert_numbers(
        r#"
const lists = new Map<string, number[]>();
export function run(n: number): number {
    lists.set("a", [n]);
    return lists.delete("a") && lists.size === 0 ? 1 : 0;
}
"#,
        &[("run", &[4.0], 1.0)],
    )
}

#[test]
fn iteration_binds_each_value_after_reading_the_live_source() -> anyhow::Result<()> {
    assert_numbers(
        r#"
export function modes(flag: number) {
    const source = [1], alias: any = source;
    const key: any = flag ? Symbol.iterator : "extra";
    alias[key] = () => [7].values();
    function first(...args: number[]) { return args[0]; }
    function read(items: number[]) {
        for (const n of items) return n;
        return -1;
    }
    function* relay() { yield* source; }
    const iterated = read(source);
    if (source[Symbol.iterator]().next().value !== iterated) return -1;
    if (Array.from(source)[0] !== iterated) return -2;
    return first.apply(null, source) * 1000 + first(...source) * 100
        + iterated * 10 + Number(relay().next().value);
}

export function run() {
    const values = [1, 2];
    const alias = values;
    const shared = [], distinct = [];
    for (var item of values) {
        if (item === 1) alias.push(3);
        shared.push(() => item);
    }
    for (let item of alias) distinct.push(() => item);
    let last = 0;
    for ([last] of [[item], [item + 1]]) {}
    return shared[0]() * 100 + distinct[0]() * 10 + last;
}

export function cleared() {
    const box: {item?: string} = {item: "present"};
    const source: any = {
        [Symbol.iterator]() { return this; },
        next() { box.item = undefined; return {value: 7, done: false}; }
    };
    if (box.item !== undefined) {
        for (const n of source) return n === 7 && (box.item ?? "missing") === "missing" ? 7 : 0;
    }
    return -1;
}

export function projected() {
    const row = [1];
    const source: any = {};
    source[Symbol.iterator] = () => ({ next() { return { done: false, value: row }; } });
    function mutate(input: any) {
        for (const item of input) { item[0] = undefined; break; }
    }
    mutate(source);
    return row[0] === undefined ? 1 : 0;
}

export function closed() {
    let calls = 0;
    const source = {};
    source[Symbol.iterator] = () => ({
        next() { return { done: false, value: 7 }; },
        return() { calls++; return {}; }
    });
    const [item] = source;
    return item === 7 ? calls : 0;
}

export function saved() {
    var source = {};
    source[Symbol.iterator] = function* () { yield 7; };
    const previous = source;
    source = {};
    const [item] = previous;
    const receiver: any = {};
    receiver[Symbol.iterator] = previous[Symbol.iterator];
    for (const next of receiver) return item === 7 && next === item ? 7 : 0;
    return -1;
}

interface Definition { closure: Scope[] }
interface Scope { definitions: Map<string, Definition[]> }
const functions: any = {
    define(name: string, scopes: Scope[]): Scope[] {
        const scope: Scope = { definitions: new Map() };
        const definitions = scope.definitions.get(name) || [];
        const definition: Definition = { closure: [] };
        definitions.push(definition);
        scope.definitions.set(name, definitions);
        const stack = [...scopes, scope];
        definition.closure = stack;
        return stack;
    },
    replace(target: any) { target[Symbol.iterator] = function* () { yield 5; }; }
};
export function recursive(): number {
    functions[["re", "place"].join("")]({});
    const stack: Scope[] = functions[["de", "fine"].join("")]("f", []);
    return stack[0]!.definitions.get("f")![0]!.closure.length;
}
"#,
        &[
            ("run", &[], 314.0),
            ("modes", &[1.], 1777.),
            ("modes", &[0.], 1111.),
            ("closed", &[], 1.0),
            ("saved", &[], 7.0),
            ("projected", &[], 1.0),
            ("cleared", &[], 7.0),
            ("recursive", &[], 1.0),
        ],
    )
}

#[test]
fn a_key_of_unknown_type_can_install_an_iterator() -> anyhow::Result<()> {
    assert_numbers(
        r#"
export function total(flag: number): number {
    const named: any = {price: 1}, digits: any = () => [4, 2].values();
    const key: any = flag ? Symbol.iterator : "extra";
    named[key] = digits;
    let total = 0;
    try {
        for (const item of named) total = total * 10 + item;
        const [head] = named;
        return [...named].length * 1000 + total * 10 + head;
    } catch (error) { return error instanceof TypeError ? -1 : -2; }
}
"#,
        &[("total", &[1.], 2424.), ("total", &[0.], -1.)],
    )
}

#[test]
fn sparse_arrays_preserve_presence_and_iteration() -> anyhow::Result<()> {
    assert_numbers(
        r#"
        function sparse() {
            const values: number[] = [3, 1, 2];
            delete values[1];
            return values.slice().concat([]);
        }
        export function spliced() {
            const values = sparse();
            const copy = values.toSpliced(-1, 1, 4, 5);
            if (1 in values || values.length !== 3 || values[2] !== 2) return -1;
            if (!(1 in copy) || copy[1] !== undefined || copy.join() !== "3,,4,5") return 2;
            if (copy.toSpliced().length !== 4 || copy.toSpliced(1, undefined).length !== 4) return -2;
            return copy.toSpliced(1).length;
        }
        export function sorted() {
            const values = sparse();
            if (!new Set(values).has(undefined)) return 1;
            const copy = values.toSorted();
            values.sort();
            if (values[0] !== 2 || values[1] !== 3 || 2 in values) return 2;
            if (copy[0] !== 2 || copy[1] !== 3 || !(2 in copy) || copy[2] !== undefined) return 3;
            return 0;
        }"#,
        &[("sorted", &[], 0.0), ("spliced", &[], 1.0)],
    )?;
    assert_numbers(
        r#"
        export function grow() {
            const values: number[] = [];
            values[4] = 7;
            let visits = 0;
            const mapped = values.map(x => { visits++; return 2*x; });
            return visits === 1 && Object.keys(mapped).join(",") === "4" && mapped[4] === 14 ? 1 : 0;
        }"#,
        &[("grow", &[], 1.0)],
    )?;
    assert_numbers(
        r#"
export function presence() {
 const a = [,3,undefined,,1];
 if(a.length!==5 || 0 in a || !(2 in a) || 3 in a || !(4 in a))return 1;
 if(a[0]!==undefined || a.at(3)!==undefined || a[8]!==undefined)return 2;
 if(Object.keys(a).join(',')!=='1,2,4' || a.join('|')!=='|3|||1')return 3;
 let calls=0;
 const mapped=a.map((x,i)=>{calls++;return i;});
 if(calls!==3 || mapped.length!==5 || 0 in mapped || 3 in mapped || mapped[4]!==4)return 4;
 if(a.filter(()=>true).length!==3 || a.indexOf(undefined)!==2 || !a.includes(undefined))return 5;
 const holes = [,,];
 if(holes.length!==2 || Object.keys(holes).length!==0 || holes.indexOf(undefined)!==-1 || !holes.includes(undefined))return 6;
 let visited=0;
 holes.find((v)=>{if(v===undefined)visited++;return false;});
 if(visited!==2 || holes.some(()=>true) || !holes.every(()=>false))return 7;
 const nullable=[,null,undefined];
 if(0 in nullable || nullable[0]!==undefined || nullable[1]!==null || !(2 in nullable))return 8;
 const copied=Array.from(nullable);
 if(!(0 in copied) || copied[0]!==undefined || copied[1]!==null || copied[1]!=copied[2])return 12;
 const nested=[undefined,[,1],,[,2,,]];
 if(nested.flat().join(',')!==',1,2' || nested.flat().length!==3 || !(0 in nested.flat()))return 9;
 const leaf=[undefined];
 const layers=[1,[null,leaf]];
 const shallow=layers.flat(1);
 const deep=layers.flat(2);
 if(shallow[2]!==leaf || deep.length!==3 || !(2 in deep) || deep[2]!==undefined)return 10;
 if([1,[2,[3]]].flat(2).join(',')!=='1,2,3')return 11;
 return 0;
}

export function copies() {
 const a:(number|undefined)[]=[,3,undefined,,1];
 const sliced=a.slice(0,4);
 if(sliced.length!==4 || 0 in sliced || 3 in sliced || !(2 in sliced))return 1;
 const concat=a.concat(a);
 if(concat.length!==10 || 0 in concat || 5 in concat || !(7 in concat))return 2;
 const pushed:(number|undefined)[]=[];
 pushed.push(...a);
 if(!(0 in pushed) || pushed.length!==5)return 3;
 const flat=a.flat(0);
 if(flat.length!==3 || flat[0]!==3 || flat[1]!==undefined)return 4;
 const segments:number[][]=[[4],,[5]];
 const spreadConcat=a.concat(...segments);
 if(spreadConcat.length!==8 || !(6 in spreadConcat) || spreadConcat[6]!==undefined || spreadConcat[7]!==5)return 5;
 return 0;
}
export function mutation() {
 const a:(number|undefined)[]=[,3,undefined,,1];
 const alias=a;
 a.sort((a,b)=>a-b);
 if(a!==alias || a[0]!==1 || a[1]!==3 || !(2 in a) || 3 in a || 4 in a)return 1;
 a.reverse();
 if(0 in a || 1 in a || !(2 in a) || a[3]!==3 || a[4]!==1)return 2;
 a[0]=9;
 if(!(0 in a) || a[0]!==9)return 3;
 delete a[3];
 if(3 in alias || alias.length!==5)return 4;
 a.push(7);
 if(!(5 in a) || a.pop()!==7 || a.length!==5)return 5;
 const b:(number|undefined)[]=[,4,,2];
 if(b.reduce((a,b)=>a+b)!==6 || b.reduceRight((a,b)=>a-b)!==-2)return 6;
 let caught=0;
 try{[,,].reduce((a,b)=>a+b);}catch(e){if(e instanceof TypeError)caught++;}
 if(caught!==1)return 7;
 let calls=0;
 const c:(number|undefined)[]=[1,2,3];
 const mapped=c.map((v,i)=>{calls++;if(i===0)delete c[1];return v;});
 if(calls!==2 || mapped.length!==3 || 1 in mapped)return 8;
 try { delete a['length']; return 9; } catch(e) { if(!(e instanceof TypeError))return 10; }
 if(false in a || null in a)return 11;
 if(b.unshift(7,8)!==6 || 2 in b || 4 in b || b[3]!==4 || b[5]!==2)return 12;
 if(b.unshift()!==6 || b.shift()!==7 || b[0]!==8 || 1 in b)return 13;
 const obj:any={0:"a",2:"c",length:3};
 if(Array.prototype.unshift.call(obj,"x","y")!==5 || obj[2]!=="a" || 3 in obj || obj[4]!=="c")return 14;
 return 0;
}
export function materialization() {
 const mapped:(number|undefined)[]=[,1,,2].map(x=>x*2);
 const spread=[...mapped];
 const from=Array.from(mapped);
 const reverse=mapped.toReversed();
 const sorted=mapped.toSorted((a,b)=>a-b);
 const replaced=mapped.with(1,9);
 if(!(0 in spread) || spread[0]!==undefined || !(0 in from))return 1;
 if(reverse[0]!==4 || reverse[1]!==undefined || !(1 in reverse))return 2;
 if(sorted[0]!==2 || sorted[1]!==4 || sorted[2]!==undefined || !(2 in sorted))return 3;
 if(replaced[1]!==9 || replaced[0]!==undefined || !(0 in replaced))return 4;
 let count=0;
 for(const item of mapped){if(item===undefined)count++;}
 if(count!==2)return 5;
 const entries=Array.from(mapped.entries());
 if(entries[0][0]!==0 || entries[0][1]!==undefined)return 6;
 if(Object.values(mapped).join(',')!=='2,4')return 7;
 return 0;
}
function throughAlias(values:number[], erase:boolean) {
 if(erase)delete values[0];
 return values;
}
export function aliases(flag:number) {
 const dense:number[]=[11,12];
 const sparse:number[]=[21,22];
 delete sparse[0];
 const chosen=flag===0?dense:sparse;
 const record={values:chosen};
 const alias=throughAlias(record.values, flag===2);
 const copied=alias.concat();
 const joined=dense.concat(dense,copied);
 const missing=flag!==0;
 if((0 in alias)===missing || (0 in copied)===missing || (4 in joined)===missing)return 1;
 if(missing && (alias[0]!==undefined || copied[0]!==undefined || joined[4]!==undefined))return 2;
 const materialized:(number|undefined)[]=[...copied];
 if(!(0 in materialized) || materialized.length!==2)return 3;
 if(dense[0]!==11 || !(0 in dense))return 4;
 return 0;
}
export function references() {
 const a:(string|undefined)[]=[,'a',,'b'];
 for(let i=0;i<80;i++)a.push('x'+i);
 const b=a.concat(a);
 if(b.length!==168 || 0 in b || 84 in b || b[85]!=='a' || b[167]!=='x79')return 1;
 b.reverse();
 if(b[0]!=='x79' || 167 in b || 83 in b)return 2;
 const c=structuredClone(a);
 if(c===a || 0 in c || 2 in c || c[1]!=='a' || c.length!==84)return 3;
 const short:(string|undefined)[]=[,'a',undefined];
 if(JSON.stringify(short)!=='[null,"a",null]')return 4;
 const obj={items:short};
 if(JSON.stringify(obj)!=='{"items":[null,"a",null]}')return 5;
 if(Object.keys(short).join(',')!=='1,2')return 6;
 short.pop();short.pop();short.pop();short.push('new');
 if(short[0]!=='new' || !(0 in short))return 7;
 const record={name:'record'};
 const records:({name:string}|undefined)[]=[,record,undefined];
 const copy=records.slice();
 if(0 in copy || copy[1]!==record || !(2 in copy))return 8;
 const mixed:(number|string|undefined)[]=[,1,'word',undefined];
 if(JSON.stringify(mixed)!=='[null,1,"word",null]' || mixed[0]!==undefined)return 9;
 const integers:(bigint|undefined)[]=[,1n,2n];
 if(integers[0]!==undefined || integers.toReversed()[2]!==undefined)return 10;
 const flags:boolean[]=[,true,false];
 if(flags[0]!==undefined || flags.includes(undefined)!==true || flags.indexOf(undefined)!==-1)return 11;
 const json:(string|null)[]=JSON.parse(JSON.stringify([,'a',undefined]));
 if(!(0 in json) || json[0]!==null || json[2]!==null)return 12;
 const cause:(string|undefined)[]=[,'a',undefined];
 const err=new Error('sparse',{cause});
 if(!Array.isArray(err.cause) || Object.keys(err.cause).join(',')!=='1,2')return 13;
 return 0;
}
"#,
        &[
            ("presence", &[], 0.0),
            ("copies", &[], 0.0),
            ("mutation", &[], 0.0),
            ("materialization", &[], 0.0),
            ("aliases", &[0.0], 0.0),
            ("aliases", &[1.0], 0.0),
            ("aliases", &[2.0], 0.0),
            ("references", &[], 0.0),
        ],
    )
}

#[test]
fn large_indices_use_sparse_storage() -> anyhow::Result<()> {
    assert_numbers(
        r#"
        const last = Number("4294967294");
        export function run(): number {
            const values = [1];
            values[last] = 9;
            return values[last] === 9 && !(1 in values) ? values.length : 0;
        }
        export function growing(): number {
            const values: number[] = [];
            let k = 1;
            for (let i = 0; i < 32; i++) {
                k *= 2;
                values[k - 2] = k;
            }
            return values[k - 2];
        }"#,
        &[
            ("run", &[], 4_294_967_295.),
            ("growing", &[], 4_294_967_296.),
        ],
    )
}

#[test]
fn indexed_deletion_preserves_length_and_write_bounds() {
    let source = r#"
type Values=number[];
function erase(values:Values) { delete values[1]; }
export function run() {
 const values:Values=[10,20,30];
 const alias=values;
 let index=1;
 if(index in alias) {
   const before:number=alias[index];
   erase(values);
   if(before!==20 || alias[index]!==undefined)return 8;
 }
 index=0;
 if(index in alias) {
   index=1;
   if(alias[index]!==undefined)return 9;
 }
 if(values.length!==3 || 1 in alias || alias[1]!==undefined)return 1;
 if(values.map(x=>x+1).length!==3 || 1 in values.map(x=>x+1))return 2;
 const reversed=values.toReversed();
 if(reversed.length!==3 || !(1 in reversed) || reversed[1]!==undefined)return 7;
 let typed=0;
 if([...values].length!==3)return 13;
 const segments:number[][]=[values,values];
 delete segments[0];
 if([1].concat(...segments).length!==5)return 14;
 for(const index of [1,9,0.5]){try{const read:number=values[index];typed-=read;}catch(e){if(e instanceof TypeError)typed++;}}
 const widened:(number|undefined)[]=[...values];
 if(typed!==3 || widened[1]!==undefined || !(1 in widened))return 7;
 if('01' in values || '-0' in values || !(0 in values) || !('length' in values))return 3;
 delete values['01'];
 delete values[-1];
 delete values[9];
 if(values.length!==3 || values[0]!==10)return 4;
 const named:Values=[10,20,30];
 delete named[1];
 for(const index of [-1,1.5,4294967295,Infinity,NaN]) named[index]=99;
 if(named.length!==3 || 1 in named || Object.keys(named).join()!=="0,2,-1,1.5,4294967295,Infinity,NaN")return 5;
 values[1]=7;
 values[4]=99;
 if(3 in alias || alias.length!==5 || alias[4]!==99)return 8;
 values[3]=40;
 if(!(1 in alias) || values.length!==5 || values[3]!==40)return 6;
 const sealed:(number|undefined)[]=[,undefined];
 Object.seal(sealed);
 if(!delete sealed[0] || !delete sealed[9] || sealed.length!==2)return 9;
 try{delete sealed[1];return 10;}catch(e){if(!(e instanceof TypeError))return 11;}
 if(!(1 in sealed))return 12;
 return 0;
}
"#;
    for checked in [false, true] {
        let mut program = if checked {
            crate::core_program::Program::checked(source, "deletion.ts")
        } else {
            crate::core_program::Program::new(source)
        };
        if checked {
            program.stress_collection(true);
        }
        let (results, _) = program.call("run", &[]);
        assert_eq!(results[0].unwrap_f64(), 0.0);
        if let Some(status) = results.get(1) {
            assert_eq!(status.unwrap_i32(), 0);
        }
    }
    // The only deletion reaches the array through a tuple element.
    let tuple = "export function run(){ const pair:[number[],string]=[[4,5,6],'x'];
 const erase=(target:[number[],string])=>{ delete target[0][0]; };
 erase(pair);
 return 0 in pair[0] ? -1 : pair[0].length; }";
    let (results, _) = crate::core_program::Program::new(tuple).call("run", &[]);
    assert_eq!(results[0].unwrap_f64(), 3.0);
}

#[test]
fn an_object_keeps_its_integrity_level() -> anyhow::Result<()> {
    let (dictionary, record) = ("Record<string, number>", "{ tea: number; milk?: number }");
    for (shape, level, change) in [
        (dictionary, "freeze", "prices.tea = 4"),
        (dictionary, "seal", "delete prices.tea"),
        (dictionary, "preventExtensions", "prices.milk = 1"),
        (record, "seal", "prices.milk = 1"),
        (record, "preventExtensions", "prices.milk = 1"),
    ] {
        assert_numbers(
            &format!(
                r#"
export function rejected(): number {{
  const prices: {shape} = {{ tea: 3 }};
  Object.{level}(prices);
  try {{ {change}; }} catch {{ return prices.tea; }}
  return 0;
}}
"#
            ),
            &[("rejected", &[], 3.0)],
        )?;
    }
    Ok(())
}

#[test]
fn tuple_fields_keep_their_types_after_a_method_updates_another_slot() -> anyhow::Result<()> {
    assert_numbers(
        r#"
        class Counter {
            pair: [string | null, number] = ["abc", 1];
            bump() { this.pair[1]++; }
            size() { return this.pair[0] !== null ? this.pair[0].length : 0; }
        }
        export function run() {
            const c = new Counter();
            c.bump();
            return c.size() * c.pair[1];
        }"#,
        &[("run", &[], 6.)],
    )
}

#[test]
fn iterated_rows_keep_their_slot_types_after_a_compound_write() -> anyhow::Result<()> {
    assert_numbers(
        r#"
        export function run() {
            const rows: [string | null, number][] = [["abc", 2], [null, 3]];
            for (const row of rows) row[1] *= 2;
            let total = 0;
            for (const row of rows) total += row[0] !== null ? row[0].length * row[1] : row[1];
            return total;
        }"#,
        &[("run", &[], 18.)],
    )
}

#[test]
fn every_write_to_a_tuple_reaches_its_typed_view() -> anyhow::Result<()> {
    assert_numbers(
        r#"
        export function run(i: number) {
            const pair: [string | null, number] = ["abc", 1];
            function replace(k: number) { (pair as any)[k] = 3; }
            const n = pair[0] !== null ? pair[0].length : 0;
            replace(i);
            return n * 10 + Number(pair[i]);
        }"#,
        &[("run", &[0.], 33.), ("run", &[1.], 33.)],
    )?;
    for view in ["pair.slots", "hidden(pair).slots"] {
        for (edit, expected) in [
            ("slots.push(5)", 313.0),
            ("slots.pop()", 111.0),
            ("slots.unshift(7)", 373.0),
            ("slots.splice(0, 1)", 121.0),
            ("slots.length = 1", 111.0),
            ("slots[n + 2] = 1", 413.0),
            ("delete slots[1]", 211.0),
        ] {
            let source = format!(
                r#"
interface Pair {{ slots: [number, number] }}
const hidden = (value: any): any => JSON.parse("true") ? value : null;
const first = (pair: Pair) => pair.slots[0];
export function run(n: number) {{
    const pair: Pair = {{ slots: [n, 2] }};
    if (first(pair) !== n) return -1;
    const slots: any = {view};
    {edit};
    return pair.slots.length * 100 + first(pair) * 10 + Object.keys(pair.slots).length;
}}
"#
            );
            assert_numbers(&source, &[("run", &[1.], expected)])
                .with_context(|| format!("{edit} through {view}"))?;
        }
    }
    assert_numbers(
        r#"
export function run(): number {
    const pair: [number, string] = [1, "a"];
    const values: unknown[] = [pair, 5];
    (values[0] as [number, string])[1] = "bcd";
    return pair[1].length;
}
"#,
        &[("run", &[], 3.0)],
    )
}
