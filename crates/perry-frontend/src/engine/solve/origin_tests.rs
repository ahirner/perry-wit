use super::{
    index::Evidence,
    member::{Object, Port},
    property::{
        Part::{self, *},
        Property,
        Selector::{self, Member},
    },
    tests::owner,
    *,
};
use crate::engine::relation::OriginId;
use crate::engine::types::Aggregate;
use crate::engine::types::TyKind;
use perry_hir::ir::Stmt;
use std::collections::BTreeSet;

type Objects = BTreeSet<OriginId>;

fn objects(values: &[Value]) -> Objects {
    values
        .iter()
        .filter_map(|v| match v.origin {
            Provenance::Object(id) => Some(id),
            _ => None,
        })
        .collect()
}

struct Inspection {
    status: Option<transfer::Bodies>,
    graph: Kernel,
    types: TypeTable,
    locals: HashMap<String, Vec<Value>>,
    code: Vec<String>,
    escaped: Objects,
}

fn inspect(source: &str) -> Inspection {
    let ctx = Context::new();
    let world = crate::wit::WorldTypes::default();
    let files = Default::default();
    let source = perry_input::prepare(source, "origins.ts", &files, &world, None)
        .unwrap()
        .source;
    let mut types = TypeTable::new(&ctx);
    let mut program = Program::new(&ctx, &source.bodies, &mut types);
    let mut graph = Kernel::default();
    let owner = program.enter(&mut graph.frames, TemplateId::INIT).unwrap();
    let status = program.inspect(&mut graph).unwrap();
    let mut locals = HashMap::default();
    let body = &program.code[TemplateId::INIT.index()];
    for stmt in program.index.view(TemplateId::INIT).body {
        if let Stmt::Let { id, name, .. } = stmt {
            let at = body.locals[id];
            let slot = owner.local(at);
            locals.insert(name.to_string(), graph.values(slot));
        }
    }
    let code = (0..program.code.len())
        .map(|id| program.index.view(TemplateId(id as u32)).name.to_string())
        .collect();
    let escaped = objects(&graph.values(owner.resolve(crate::engine::relation::Place::Outside)));
    Inspection {
        status,
        graph,
        types,
        locals,
        code,
        escaped,
    }
}

impl Inspection {
    fn ids(&self, name: &str) -> Objects {
        objects(&self.locals[name])
    }
    fn single(&self, name: &str) -> OriginId {
        let ids = self.ids(name);
        assert_eq!(ids.len(), 1, "{name} = {ids:?}");
        *ids.first().unwrap()
    }
    fn aliases(&self, name: &str, other: &str) -> bool {
        self.ids(name).contains(&self.single(other))
    }
    fn expect(&self, names: &[&str], inputs: &[&str]) {
        let expected = inputs.iter().map(|x| self.single(x)).collect::<Objects>();
        for &name in names {
            assert_eq!(self.ids(name), expected, "{name}");
        }
    }
    fn exposed(&self, name: &str) -> bool {
        self.escaped.contains(&self.single(name))
    }
    fn open(&self, name: &str) -> bool {
        self.locals[name]
            .iter()
            .any(|v| v.origin == Provenance::Open)
    }
    fn keys(&self, name: &str) -> Vec<(Part, Property)> {
        let object = Object::Local(self.single(name));
        self.graph
            .rows
            .accesses()
            .filter(|a| a.object == object)
            .filter_map(|a| match (a.port, a.property) {
                (Port::Write(_), Member(part, key)) => Some((part, key)),
                _ => None,
            })
            .collect()
    }
    fn read(&mut self, name: &str, property: Selector) -> Vec<Value> {
        let base = Object::Local(self.single(name));
        let slot = self.graph.slot();
        self.graph
            .access(&self.types, base, property, Port::Read(slot));
        self.graph.values(slot)
    }
    fn items(&mut self, name: &str) -> Vec<Value> {
        self.read(name, Member(Data, Property::Element))
    }
    fn ty(&mut self, name: &str) -> Ty {
        let values = &self.locals[name];
        if values.is_empty() {
            return Ty::BOTTOM;
        }
        let members: Vec<_> = values.iter().map(|v| v.ty).collect();
        self.types.union(&members)
    }
    fn work(&self) -> [usize; 3] {
        [
            self.graph.rows.offers,
            self.graph.rows.accesses().count(),
            self.graph.frames.items.len(),
        ]
    }
}
#[test]
fn arithmetic_follows_each_call_binding_through_a_shared_capture() {
    let mut facts = inspect(
        r#"
        function step(n:any) { const inc=()=>++n; return inc(); }
        function add(x:any,y:any) { return x+y; }
        const big=step(1n), count=step(1);
        const exact=add(big,1n), label=add("v",big), total=add(count,1);
        const pair={x:big}, alias=pair;
        const next=++alias.x;
        const stored=pair.x;
    "#,
    );
    for name in ["big", "exact", "next", "stored"] {
        assert_eq!(facts.ty(name), Ty::BIGINT, "{name}");
    }
    assert_eq!(facts.ty("label"), Ty::STRING);
    assert_eq!(facts.ty("total"), Ty::NUMBER);
}

fn check_growth(mut compile: impl FnMut(usize) -> [usize; 3]) {
    let counts = [4, 8, 16].map(&mut compile);
    for (index, metric) in ["offers", "property accesses", "call frames"]
        .into_iter()
        .enumerate()
    {
        let [small, medium, large] = counts.map(|row| row[index]);
        assert!(
            small > 0 && large.saturating_sub(medium) <= 2 * medium.saturating_sub(small),
            "{metric} at 4, 8 and 16: {small}, {medium}, {large}"
        );
    }
}

impl Kernel {
    fn capability(&mut self, base: Slot, key: Slot, part: Part, port: Port<Slot>) {
        self.agenda.push(fact::Fact::Consume(
            base,
            fact::Use::Capability(0, OriginId::module(0), key, part, port),
        ));
        self.flush();
    }
}

fn key_value(key: Property) -> Value {
    Value {
        ty: Ty::NUMBER,
        origin: Provenance::Key(key),
    }
}

#[test]
fn overlapping_sets_have_one_key_across_sparse_word_boundaries() {
    let mut g = Kernel::default();
    let values: Vec<_> = (0..=4098)
        .map(|_| Value::dynamic(Provenance::Object(g.object())))
        .collect();
    let low: Vec<usize> = (0..20).map(|i| i * 32).collect();
    let middle: Vec<_> = (10..30).map(|i| i * 32 + 1).collect();
    let high: Vec<_> = (100..120).map(|i| i * 32).collect();
    let sparse = vec![0, 15 * 32 + 2, 4098];
    for (xs, ys) in [
        (&vec![4096, 32, 0, 31], &vec![31, 63, 32]),
        (&low, &middle),
        (&low, &high),
        (&middle, &sparse),
        (&sparse, &high),
    ] {
        let [a, b, x, y] = [(); 4].map(|_| g.slot());
        for (input, at) in [(xs, a), (ys, b)] {
            for &i in input {
                g.add(at, values[i]);
            }
        }
        for (from, to) in [(a, x), (b, x), (b, y), (a, y), (x, y)] {
            g.edge(from, to);
        }
        let expected: Objects = xs
            .iter()
            .chain(ys)
            .map(|&i| match values[i].origin {
                Provenance::Object(id) => id,
                _ => unreachable!(),
            })
            .collect();
        for at in [x, y] {
            let delivered = g.values(at);
            assert_eq!(delivered.len(), expected.len());
            assert_eq!(objects(&delivered), expected);
        }
    }
}

#[test]
fn a_missing_member_wakes_the_reader_and_changes_the_current_lookup() {
    let mut s = inspect(
        "const box = {}, other = {}, item = [1]; const alias = box; console.log(alias, other, item)",
    );
    let [receiver, alias, other, item] =
        ["box", "alias", "other", "item"].map(|name| s.single(name));
    let g = &mut s.graph;
    let key = Property::Field(s.types.intern_name("child"));
    let [first, paired, stored] = [(); 3].map(|_| g.slot());
    g.add(stored, Value::dynamic(Provenance::Object(item)));
    g.data(&s.types, receiver, key, Port::Read(first));
    for base in [receiver, other] {
        g.data(&s.types, base, key, Port::Read(paired));
    }
    assert_eq!(g.read(first, owner(), &s.types), Evidence::Pending);
    g.data(&s.types, other, key, Port::Write(stored));
    assert_eq!(objects(&g.values(paired)), [item].into());
    assert!(g.values(first).is_empty());
    g.wave();
    g.data(&s.types, alias, key, Port::Write(stored));
    assert!(g.wave().contains(&Reader(owner(), 0)));
    assert_eq!(objects(&g.values(first)), [item].into());
    g.data(&s.types, alias, key, Port::Write(stored));
    assert!(g.wave().is_empty());
    g.add(stored, Value::dynamic(Provenance::Object(other)));
    assert_eq!(objects(&g.values(first)), [item, other].into());
}

#[test]
fn a_late_inspection_slot_cannot_detach_an_earlier_alias() {
    let mut g = Kernel::default();
    let types = TypeTable::fixture();
    let child = Object::Local(g.object());
    let [a, b, pair, chain, slot] = [(); 5].map(|_| g.slot());
    g.edge(a, pair);
    g.edge(b, pair);
    g.access(&types, child, Selector::Prototype, Port::Read(chain));
    assert_eq!(g.read(chain, owner(), &types), Evidence::Pending);
    g.access(&types, child, Selector::Prototype, Port::Write(slot));
    let id = g.object();
    let base = Value::dynamic(Provenance::Object(id));
    g.add(slot, base);
    assert_eq!(g.wave(), [Reader(owner(), 0)]);
    assert_eq!(g.values(chain), [base]);
    let [key, unknown, descriptor, getter, setter, data] = [(); 6].map(|_| g.slot());
    let saved = Value::dynamic(Provenance::Object(g.object()));
    g.add(descriptor, saved);
    g.add(key, key_value(Property::item(4)));
    g.add(a, base);
    g.capability(a, key, Descriptor, Port::Write(descriptor));
    g.edge(pair, chain);
    g.capability(chain, key, Getter, Port::Read(getter));
    g.capability(chain, unknown, Setter, Port::Read(setter));
    g.access(
        &types,
        Object::Local(id),
        Member(Data, Property::item(4)),
        Port::Read(data),
    );
    assert_eq!(g.values(getter), [saved]);
    assert!(g.values(setter).is_empty());
    assert_eq!(g.values(data), [Value::dynamic(Provenance::Open)]);
    g.add(unknown, Value::scalar(Ty::STRING));
    g.add(unknown, Value::scalar(Ty::NUMBER));
    assert_eq!(g.values(setter), [saved]);
    assert_eq!(g.values(chain), [base]);
    assert_eq!(
        g.rows
            .accesses()
            .filter(|a| a.property == Member(Setter, Property::Any))
            .count(),
        1
    );
}

#[test]
fn accessor_connections_follow_growth_on_the_same_call_edge() {
    let mut g = Kernel::default();
    let types = TypeTable::fixture();
    let [
        prior,
        other,
        added,
        actuals,
        receiver,
        key,
        target,
        unrelated,
    ] = [(); 8].map(|_| g.slot());
    g.add(key, key_value(Property::item(1)));
    let mut descriptors = Vec::new();
    for at in [prior, added, other] {
        let obj = g.object();
        g.add(at, Value::dynamic(Provenance::Object(obj)));
        let slot = g.slot();
        let value = Value::dynamic(Provenance::Object(g.object()));
        g.add(slot, value);
        descriptors.push(value);
        g.capability(at, key, Descriptor, Port::Write(slot));
    }
    g.edge(prior, actuals);
    g.edge(actuals, receiver);
    g.capability(receiver, key, Getter, Port::Read(target));
    g.capability(other, key, Getter, Port::Read(unrelated));
    assert_eq!(g.values(target), descriptors[..1]);
    g.read(target, owner(), &types);
    g.edge(added, actuals);
    assert_eq!(g.wave(), [Reader(owner(), 0)]);
    g.edge(actuals, receiver);
    assert!(g.wave().is_empty());
    assert_eq!(g.values(target), descriptors[..2]);
    assert_eq!(g.values(unrelated), descriptors[2..]);
}

#[test]
fn computed_global_members_distinguish_constructors_and_absent_keys() {
    let facts = inspect(
        r#"
        const realm: any = globalThis;
        const direct = TypeError, other = RangeError;
        const viaRealm = realm.globalThis.TypeError;
        const bag: any = { cause: direct };
        const key = "cause";
        const alias = bag[key], unknown=bag.absent;
        "#,
    );
    let constructors = |name: &str| {
        facts.locals[name]
            .iter()
            .filter_map(|v| match facts.types.kind(v.ty) {
                TyKind::Func(f) => Some(f),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let ty = constructors("direct");
    assert_eq!(ty.len(), 1);
    assert_eq!(constructors("alias"), ty);
    assert_eq!(constructors("viaRealm"), ty);
    let range = constructors("other");
    assert_eq!(range.len(), 1);
    assert_ne!(range, ty);
    assert!(constructors("unknown").is_empty());
}

#[test]
fn descriptor_derivations_survive_late_consumers_and_cycles() {
    for count in [8, 16, 32] {
        let mut g = Kernel::default();
        let [source, early, late, base, descriptor] = [(); 5].map(|_| g.slot());
        let receiver = g.object();
        g.add(base, Value::dynamic(Provenance::Object(receiver)));
        g.capability(base, late, Descriptor, Port::Write(descriptor));
        g.edge(source, early);
        let start = g.rows.offers;
        let mut keys = Vec::new();
        for i in 0..count {
            if i == count / 2 {
                g.edge(early, late);
                g.edge(late, early);
            }
            keys.push(key_value(Property::item(i)));
            g.add(source, keys[i]);
            assert_eq!(g.values(early), keys);
            g.edge(source, early);
        }
        assert_eq!(g.values(late), keys);
        assert_eq!(g.rows.offers - start, 4 * count);
        let unknown = [Ty::STRING, Ty::NUMBER].map(Value::scalar);
        for value in unknown {
            g.add(source, value);
        }
        assert!(g.values(source).ends_with(&unknown));
        let writes: Vec<_> = g.rows.accesses().map(|a| a.property).collect();
        let mut expected: Vec<_> = (0..count)
            .map(|i| Member(Descriptor, Property::item(i)))
            .collect();
        expected.push(Member(Descriptor, Property::Any));
        assert_eq!(writes, expected);
    }
}

#[test]
fn projections_retain_the_stored_objects_across_replacement() {
    let s = inspect(
        r#"
const a: number[] = [1], b: number[] = [2]
const rows: Array<[number[], number[]]> = []
rows[0] = [a, b]
const first = rows[0][0]
const second = rows[0][1]
function configure(obj: {list: number[], metadata: {version: number}}) {
    obj.metadata.version++
}
const box = {list: a, metadata: {version: 0}}
configure(box)
const old = box.list
box.list = b
const current = box.list
const alias = box
if (JSON.parse("true")) alias.list = a
const joined = box.list
const branch = {list: a}
if (JSON.parse("true")) branch.list = b
const conditional = branch.list
const loop = {list: a}
for (let i = 0; i < 2; i++) {
    console.log(loop.list)
    loop.list = b
}
const after = loop.list
const pending = {list:a}, unrelated = {list:a}
const wrapped = {item:pending}
Promise.resolve(0).then(() => { wrapped.item.list = b })
const beforeJob = pending.list
await 0
const afterJob = pending.list
const stable = unrelated.list
console.log(beforeJob, afterJob, stable)
console.log(first, second, old, current, joined, conditional, after)
"#,
    );

    assert_ne!(s.single("a"), s.single("b"));
    s.expect(&["first", "old", "beforeJob", "stable"], &["a"]);
    s.expect(&["second", "current"], &["b"]);
    s.expect(&["joined", "conditional", "after", "afterJob"], &["a", "b"]);
}

#[test]
fn prototype_lookup_follows_replacements_but_copying_skips_inherited_fields() {
    let s = inspect(
        r#"
const row = [1]
const proto = {row}
const child = Object.create(proto)
const inherited = child.row
const data = [2]
child.data = data
const entry = Object.entries(child)[0][1]
const value = Object.values(child)[0]
const copy = Object.assign({}, child)
const own = copy.row
Object.setPrototypeOf(child, null)
Reflect.setPrototypeOf(proto, child)
console.log(inherited, own, entry, value)
"#,
    );

    assert!(s.aliases("inherited", "row"));
    assert!(!s.aliases("own", "row"));
    for name in ["entry", "value"] {
        assert!(s.aliases(name, "data"));
        assert!(!s.aliases(name, "row"));
    }
    assert_ne!(s.single("proto"), s.single("child"));
}

#[test]
fn discarded_calls_rebase_writes_and_returns_together() {
    let mut s = inspect(
        r#"
function put(rows: Array<[number[], string]>, a: number[]) { rows.push([a,"x"]); }
function first(x: number[], y: number[], flag: boolean) {
  (flag ? x : y).push(5);
  return x;
}
function twins(n: number, out: number[][]) {
  const z = [n];
  out.push(z);
  return {x:z, y:z, w:[n]};
}
const a = [1], b = [2];
const left: Array<[number[], string]> = [], right: Array<[number[], string]> = [];
put(left, a); put(right,b);
const l = left[0][0], r = right[0][0];
const wider: (number | undefined)[] = l;
wider[0] = undefined;
const x = first(a, b, true), same = first(a, a, false);
const out: number[][] = [], more: number[][] = [];
const one = twins(1, out), two = twins(2, more);
const ox = one.x, oy = one.y, ow = one.w, tx = two.x, ty = two.y;
const saved = out[0], savedAgain = more[0];
console.log(x, same, l, r, ox, oy, ow, tx, ty, saved, savedAgain);
"#,
    );

    for name in ["a", "b", "ox", "ow", "tx"] {
        s.single(name);
    }
    assert_ne!(s.single("a"), s.single("b"));
    s.expect(&["l", "x", "same"], &["a"]);
    s.expect(&["r"], &["b"]);
    assert!(s.items("l").iter().any(|v| v.ty == Ty::VOID));
    assert!(!s.items("r").iter().any(|v| v.ty == Ty::VOID));
    assert_ne!(s.single("ox"), s.single("ow"));
    assert_ne!(s.single("ox"), s.single("tx"));
    s.expect(&["oy", "saved"], &["ox"]);
    s.expect(&["ty", "savedAgain"], &["tx"]);
}

#[test]
fn lexical_bindings_and_recursion_keep_their_callers() {
    let s = inspect(
        r#"
const a = [1], b = [2];
let shared = a;
function publish(v: number[]) { shared = v; }
function makePair(v: number[]) {
  let saved = v;
  const box = {list:v};
  const original = () => box.list;
  const read = () => saved;
  const write = (value: number[]) => { saved = value };
  return {read, write, original};
}
function pass(x: number[], n: number): number[] {
  return n > 0 ? pass(x, n-1) : x;
}
function make(n: number): {list:number[]} {
  return n > 0 ? make(n - 1) : {list:[n]};
}
type Holder = {list: number[]};
function read(v: Holder) { return v.list; }
function together(u: Holder, v: Holder) { return {l:read(u), r:read(v)}; }
function forward(u: Holder, v: Holder) { return together(u, v); }
const inputs = forward({list:a}, {list:b});
const nestedLeft = inputs.l, nestedRight = inputs.r;
const pair = makePair(a), other = makePair(b);
const x = pass(a, 2), y = pass(b, 1);
const l = make(3).list, r = make(2).list;
pair.write(b); publish(b);
const left = pair.read(), right = other.read(), global = shared;
const first = pair.original(), second = other.original();
console.log(x, y, l, r, left, right, global);
"#,
    );

    s.expect(&["x", "first", "nestedLeft"], &["a"]);
    s.expect(&["y", "second", "right", "nestedRight"], &["b"]);
    let (l, r) = (s.ids("l"), s.ids("r"));
    assert_eq!((l.len(), r.len()), (1, 1));
    assert!(l.is_disjoint(&r));
    s.expect(&["left", "global"], &["a", "b"]);
}

#[test]
fn module_updates_keep_their_aliases_without_specializing_readers() {
    let s = inspect(
        r#"
        const a = [1], b = [2];
        let current = a, version = 0;
        const box = {value: a};
        function get() { return current; }
        function through() { return get(); }
        function nested() { return box.value; }
        function publish(value: number[]) { current = value; box.value = value; }
        function bump() { version++; }
        function stash() { const fresh = [3]; box.value = fresh; return fresh; }
        const made = stash();
        function again() { return made; }
        const first = through();
        bump();
        publish(b);
        const second = through(), third = nested(), same = again();
    "#,
    );
    s.expect(&["first", "second"], &["a", "b"]);
    s.expect(&["third"], &["a", "b", "made"]);
    s.expect(&["same"], &["made"]);
    for name in ["get", "through", "nested", "bump", "again"] {
        let n = s
            .graph
            .frames
            .items
            .iter()
            .filter(|id| s.code[id.index()] == name)
            .count();
        assert_eq!(n, 1, "{name}");
    }
}

#[test]
fn cyclic_projected_reads_reach_past_the_context_bound() {
    let s = inspect(
        r#"
interface Link { list: number[], next?: Link }
function walk(p: Link, n: number): number[] {
  if (n > 0 && p.next) return walk(p.next, n-1);
  return p.list;
}
const a = [1], b = [2], c = [3], d = [4];
const x: Link = {list:a}, y: Link = {list:b}, z: Link = {list:c}, w: Link = {list:d};
x.next = y; y.next = z; z.next = w; w.next = x;
const selected = walk(x, 3);
console.log(selected);
"#,
    );

    s.expect(&["selected"], &["a", "b", "c", "d"]);
    assert_eq!(s.ids("selected").len(), 4);
}

#[test]
fn copying_unknown_properties_does_not_make_every_method_recursive() {
    check_growth(|width| {
        let calls: String = (0..width)
            .map(|i| format!("  ctx.op{i}?.(ctx.next{i});\n"))
            .collect();
        let mut source = format!("function visit(ctx) {{\n{calls}}}\n");
        source.push_str(
            r#"
function install(ctx, key) {
  const codec = JSON.parse("{}");
  Object.defineProperty(codec, "schema", {value: {input: node => visit(node)}});
  const other = JSON.parse('{"spec":{},"schema":{}}');
  const methods = other[key];
  ctx[key] = methods[key];
  visit(ctx);
}
const target = JSON.parse("{}");
install(target, Date.now() > 0 ? "spec" : "schema");
"#,
        );
        let s = inspect(&source);
        s.work()
    });
}

#[test]
fn copying_descriptors_keeps_methods_and_their_aliases_under_the_original_keys() {
    check_growth(|width| {
        let fields: String = (0..width).map(|i| format!(", k{i}: () => other")).collect();
        let source = r#"
const a = [1], b = [2], other = [3];
function execute() { return a; }
function mapped() { return b; }
function copy(source: any) {
  const descriptors: any = {};
  for (const key of Object.keys(source)) {
    const field = Object.getOwnPropertyDescriptor(source, key);
    descriptors[key] = field;
  }
  for (const [key, transform] of Object.entries({saved: x => x, map: x => () => other})) {
    const field = Object.getOwnPropertyDescriptor(source, key);
    if (field && "value" in field) descriptors[key] = {...field, value: transform(field.value)};
  }
  return Object.create(null, descriptors);
}
const obj = copy({execute, saved: execute, map: mapped, then: mapped FIELDS});
const alias = obj.saved(), first = obj.map(), second = obj.then();
console.log(first, second, alias);
"#
        .replace(" FIELDS", &fields);
        let s = inspect(&source);

        s.expect(&["alias"], &["a"]);
        s.expect(&["second"], &["b"]);
        assert!(s.aliases("first", "other") && !s.aliases("first", "a"));
        s.work()
    });
}

#[test]
fn shared_callbacks_do_not_expand_the_call_tree() {
    check_growth(|depth| {
        let mut source = String::from(
            r#"
const row = [1], bag = JSON.parse("{}");
function call(fn: any, x: any) { return fn(x); }
function pair(fn: any, x: any) { call(fn, x); return call(fn, x); }
bag.c0 = (x: any) => x;
"#,
        );
        for i in 1..=depth {
            source.push_str(&format!(
                "bag.c{i} = (x: any) => pair(bag.c{}, x);\n",
                i - 1
            ));
        }
        source.push_str(&format!(
            "const result = call(bag.c{depth}, row); console.log(result === row);"
        ));
        let s = inspect(&source);

        assert!(s.aliases("result", "row"));
        s.work()
    });
}

#[test]
fn copies_keep_getter_results_separate_by_key() {
    let mut s = inspect(
        r#"
const a = [1], b = [2], obj = JSON.parse("{}");
function lazy(t: any, k: string, f: any) {
  Object.defineProperty(t, k, {get:f, enumerable:true});
}
function copy(t: any) { return {...t}; }
function install(t: any) { return Object.create(null, t); }
lazy(obj, "x", () => a);
lazy(obj, "y", () => b);
for (const key of ["request", "response"]) {
  const name = key;
  lazy(obj, name, () => a);
}
const src = copy(obj), dst = install(Object.getOwnPropertyDescriptors(obj));
const request = src.request, response = dst.response;
const c = [3], either = copy(JSON.parse("true") ? obj : {x: c});
const eitherX = either.x, eitherY = either.y;
const first = src.x, second = src.y, left = dst.x, right = dst.y, missing = obj.unrelated;
function observe(set: any, row: any) {
  const local: any = {};
  Object.defineProperty(local, "item", {set});
  local.item = row;
  return {...local};
}
const saved = observe(function(value: any) { this.saved = value; }, a).saved;
const changed: any = {};
for (let key of ["x", "y"]) {
  key = "other";
  changed[key] = b;
}
const other = changed.other;
const original: any = {plain: a};
Object.defineProperty(original, "computed", {get: () => b});
const plain = Object.getOwnPropertyDescriptor(original, "plain");
const computed = Object.getOwnPropertyDescriptor(original, "computed");
const restored = Object.defineProperties({}, Object.getOwnPropertyDescriptors(original));
console.log(plain.value, computed.get, restored.plain, restored.computed);
console.log(first, second, left, right, missing, saved, request, response, other, eitherX, eitherY);
"#,
    );

    for (names, expected) in [
        (
            &["first", "left", "saved", "request", "response"][..],
            &["a"][..],
        ),
        (&["second", "right", "other", "eitherY"], &["b"]),
        (&["eitherX"], &["a", "c"]),
        (&["missing"], &[]),
    ] {
        for &name in names {
            let actual: Vec<_> = ["a", "b", "c"]
                .into_iter()
                .filter(|input| s.aliases(name, input))
                .collect();
            assert_eq!(actual, expected, "{name}");
        }
    }
    let [value, get, set, plain, computed] = ["value", "get", "set", "plain", "computed"]
        .map(|n| Property::Field(s.types.intern_name(n)));
    for (name, expected) in [("plain", &[value][..]), ("computed", &[get, set])] {
        let keys = s.keys(name);
        for key in [value, get, set] {
            assert_eq!(
                keys.contains(&(Data, key)),
                expected.contains(&key),
                "{name}.{key:?}"
            );
        }
    }
    let keys = s.keys("restored");
    assert!(keys.contains(&(Data, plain)) && keys.contains(&(Getter, computed)));
    assert!(!keys.contains(&(Getter, plain)) && !keys.contains(&(Setter, plain)));
}

#[test]
fn completion_channels_and_argument_packing_preserve_nested_refs() {
    let mut s = inspect(
        r#"
const a = [1], b = [2];
function first(...items: number[][]) { return items[0] }
function defaulted(list: number[] = a) { return list }
function put(out: number[][], item: number[]) { out[0] = item; throw item }
const rest = first(...[a]), fallback = defaulted();
const packed = new Array(a), member = packed[0];
const out: number[][] = [];
try { put(out, b) } catch (e) { console.log(e) }
const saved = out[0], copy = out.slice(), item = copy[0];
async function wrap(list: number[]) { return list }
const promised = wrap(a);
const settled = Promise.resolve(b).then(x => x);
const created = new Promise<number[]>(resolve => resolve(a));
console.log(rest, fallback, member, saved, item, promised, settled, created);
"#,
    );

    s.expect(&["rest", "fallback", "member"], &["a"]);
    s.expect(&["saved", "item"], &["b"]);
    assert_ne!(s.single("copy"), s.single("out"));
    for (name, expected) in [("promised", "a"), ("settled", "b"), ("created", "a")] {
        assert_eq!(
            objects(&s.read(name, Selector::Fulfilled)),
            s.ids(expected),
            "{name}"
        );
    }
}

#[test]
fn one_signature_serves_both_alias_patterns_in_either_order() {
    for calls in [
        "const x=pick({x:a,y:a}), y=pick({x:a,y:b});",
        "const y=pick({x:a,y:b}), x=pick({x:a,y:a});",
    ] {
        let code = format!(
            r#"
function pick<T>(v: T) {{ return v.x }}
const a: number[] = [1], b: number[] = [2];
{calls}
const wide: (number | undefined)[] = y;
wide[0] = undefined;
console.log(x,y,b);
"#
        );
        let mut s = inspect(&code);

        assert_eq!(s.code.iter().filter(|n| *n == "pick").count(), 1);
        assert_ne!(s.single("a"), s.single("b"));
        s.expect(&["x", "y"], &["a"]);
        assert_eq!(s.ty("a"), s.ty("b"));
        let fixed = s.types.array(Ty::NUMBER);
        assert_ne!(s.ty("a"), fixed);
        assert!(s.items("a").iter().any(|v| v.ty == Ty::VOID));
        assert!(!s.items("b").iter().any(|v| v.ty == Ty::VOID));
    }
}

#[test]
fn an_open_argument_takes_its_first_element_from_an_effect() {
    for declarations in [
        "const a = [], b: number[][] = [];",
        "const b: number[][] = [], a = [];",
    ] {
        let code = format!(
            r#"
function fill(out, v) {{ out.push(v); }}
{declarations}
const x = [1], y = [2];
fill(a,x); fill(b,y);
const first = a[0], second = b[0];
console.log(first,second);
"#
        );
        let mut s = inspect(&code);

        s.expect(&["first"], &["x"]);
        s.expect(&["second"], &["y"]);
        assert_eq!(objects(&s.items("a")), s.ids("x"));
        assert!(!s.items("x").is_empty());
    }
}

#[test]
fn open_writes_reach_late_children_but_not_unexposed_peers() {
    let mut s = inspect(
        r#"
function replace(box: any, list: number[]) { box.list = list }
const a = [1], b = [2], c = [3], added = [4];
const known = {list:a}, child = {list:b}, privateBox = {list:c};
const flag: boolean = Date.now() > 0;
const maybe: any = flag ? known : JSON.parse("{}");
replace(maybe, added);
const holder = {box: known};
const external: any = JSON.parse("{}");
external.retained = holder;
holder.box = child;
const globalBox = {list:[7]};
function retained() { return globalBox.list; }
function send(value: any, isolated: {list: number[]}, shared: {list: number[]}) {
  const sink: any = JSON.parse("{}");
  const result = {value};
  const read = () => isolated.list;
  const alias = shared;
  sink.process(result, () => alias.list, retained);
  console.log(read().length);
  return result;
}
const saved = [5], passed = {list:saved}, other = [6], captured = {list:other};
const returned = send(passed, privateBox, captured);
const indirect = captured.list;
const earlier = known.list, later = child.list, untouched = privateBox.list;
console.log(earlier.length, later.length, untouched.length);
"#,
    );

    assert!(s.open("maybe") && s.aliases("maybe", "known"));
    for name in ["earlier", "later"] {
        assert!(s.aliases(name, "added"), "{name}");
    }
    for name in [
        "child",
        "returned",
        "passed",
        "saved",
        "captured",
        "other",
        "globalBox",
    ] {
        assert!(s.exposed(name), "{name}");
    }
    assert!(s.open("indirect"));
    for name in ["privateBox", "c"] {
        assert!(!s.exposed(name), "{name}");
    }
    let list = Member(Data, Property::Field(s.types.intern_name("list")));
    assert_eq!(objects(&s.read("privateBox", list)), s.ids("c"));
    s.expect(&["untouched"], &["c"]);
}

#[test]
fn an_opaque_arm_keeps_aliases_and_clobbers_future_slots() {
    let mut s = inspect(
        r#"
const f = Date.now()>0 ? ((v:number[][], unused:number[]) => v) : JSON.parse("null");
const outer: number[][] = [], x = [1];
const returned = f(outer, x);
outer[0] = x;
const item = outer[0];
console.log(returned, item);
"#,
    );

    assert!(s.open("returned") && s.aliases("returned", "outer"));
    assert!(s.exposed("x") && !s.aliases("returned", "x"));
    assert!(s.open("item") && s.aliases("item", "x"));
    assert!(!s.read("x", Selector::Holes).is_empty());
}

#[test]
fn boxed_arms_return_their_allocations_and_all_possible_captures() {
    let s = inspect(
        r#"
function read(value: number[]) { return () => value; }
const left = [1], right = [2];
const pick = Date.now() > 0 ? read(left) : read(right);
const f = Date.now()>0 ? (() => [42]) : JSON.parse("null");
const result = f(), captured = pick();
function invoke(p: any) { return p.actions.pick() }
function relay(p: any) { return invoke(p) }
function forward(p: any) { return relay(p) }
const holder: any = JSON.parse("{}");
function call(fn: any, x: any) { return fn(x); }
function make(x: any) { return {value: x}; }
function pair(x: any) { return {l: make(x), r: make(x)}; }
holder.make = make;
holder.pair = pair;
const first = call(make, left), second = call(make, left), siblings = call(pair, left);
const a = siblings.l, b = siblings.r;
holder.actions = {pick};
const forwarded = forward(holder);
const object = JSON.parse("{}");
Object.defineProperty(object, "callback", {value: pick});
const selected = object.callback;
const prefix = "call";
const unrelated = object[prefix + "out"];
const table = JSON.parse("{}");
const key = `${prefix}back`;
table[key] = pick;
const matched = table.callback;
const other = table.callout;
console.log(result);
"#,
    );

    for (a, b) in [("first", "second"), ("a", "b")] {
        let (left, right) = (s.ids(a), s.ids(b));
        assert!(!left.is_empty() && !right.is_empty() && left.is_disjoint(&right));
    }
    let pick = s.ids("pick");
    assert!(!pick.is_empty());
    for name in ["selected", "matched"] {
        assert!(pick.is_subset(&s.ids(name)), "{name}");
    }
    for name in ["unrelated", "other"] {
        assert!(pick.is_disjoint(&s.ids(name)), "{name}");
    }
    for name in ["captured", "forwarded"] {
        for input in ["left", "right"] {
            assert!(s.aliases(name, input), "{name} should include {input}");
        }
    }
    assert!(s.open("result"));
    assert!(
        s.locals["result"]
            .iter()
            .any(|v| matches!(v.origin, Provenance::Object(_))
                && matches!(s.types.kind(v.ty), TyKind::Fixed(Aggregate::Array(_))))
    );
}

#[test]
fn implicit_step_writes_reach_only_the_aliased_property() {
    let source = r#"
const initial = [1], replacement = [2];
const box = {item: initial}, other = {item: initial};
const alias = box;
const source = new Int32Array([1]);
Object.assign(source, {
    [key]() {
        return { next() { alias.item = replacement; return {value: 7, done: false}; } };
    }
});
let seen = initial;
for (const n of source) { seen = box.item; break; }
const untouched = other.item;
console.log(seen === replacement, untouched === initial);
"#;
    for key in [
        "Symbol.iterator",
        r#"(JSON.parse("true") ? Symbol.iterator : "unused")"#,
    ] {
        let s = inspect(&source.replace("[key]", &format!("[{key}]")));

        s.expect(&["untouched"], &["initial"]);
        assert!(s.aliases("seen", "replacement"));
    }
}

#[test]
fn substituted_writes_invalidate_later_reads_and_preserve_shared_storage() {
    let mut s = inspect(
        r#"
function put(box:{list:number[]}, v:number[]):void { box.list=v }
const a=[1], b=[2], box={list:a}
const saved = box.list
put(box, b)
const current = box.list
console.log(saved, current)
"#,
    );

    assert_ne!(s.single("a"), s.single("b"));
    s.expect(&["saved"], &["a"]);
    s.expect(&["current"], &["a", "b"]);
    assert_eq!(s.ty("a"), s.ty("b"));
}

#[test]
fn inherited_setter_and_mutual_recursion_share_the_receiver_and_argument() {
    let s = inspect(
        r#"
class Base {
    static shared: number[] = [9];
    list: number[] = [];
    set value(v: number[]) { this.list = v; }
    read() { return this.list; }
}
class Child extends Base {
    readViaSuper() { return super.read(); }
}
function getChild() { return Child; }
function readStatic() { return Child.shared; }
function odd(v:number[],n:number):number[] {return n>0 ? even(v,n-1):v}
function even(v:number[],n:number):number[] {return n>0 ? odd(v,n-1):v}
const a=[1], box=new Child(), other=new Child();
box.value=odd(a,5);
const result=box.list, viaSuper=box.readViaSuper(), untouched=other.list;
const inheritedStatic = readStatic(), proto = Object.getPrototypeOf(getChild());
console.log(result, viaSuper, untouched, inheritedStatic, proto);
"#,
    );

    for name in ["result", "viaSuper"] {
        assert!(s.aliases(name, "a"), "{name}");
    }
    assert!(!s.aliases("untouched", "a"));
    assert!(
        s.locals["proto"]
            .iter()
            .any(|v| matches!(s.types.kind(v.ty), TyKind::ClassConstructor(_)))
    );
    s.single("inheritedStatic");
    assert!(
        s.graph
            .rows
            .accesses()
            .all(|a| !matches!((a.property, a.port), (Selector::Prototype, Port::Write(_))))
    );
}

#[test]
fn scalar_reads_follow_the_receiver_without_acquiring_its_identity() {
    let mut s = inspect(
        r#"
class Box {
    constructor(value) { this.stored = value }
    read() { return this.stored }
}
function forward(box, n) {
    if (n < 1) return box.read()
    return forward(box, n - 1)
}
function change(box) { box.stored = "later" }
const a = new Box("x"), b = new Box(10), c = new Box(20)
const text = forward(a, 2), num = forward(b, 1)
const before = forward(c, 3)
change(c)
const after = c.read()
console.log(text, num, before, after)
"#,
    );

    assert_eq!(s.ty("a"), s.ty("b"));
    assert_ne!(s.single("a"), s.single("b"));
    for (name, ty) in [("text", Ty::STRING), ("num", Ty::NUMBER)] {
        let read = s.ty(name);
        assert_eq!(s.types.widened(read), ty, "{name}");
        assert!(s.ids(name).is_empty());
    }
    for name in ["before", "after"] {
        let read = s.ty(name);
        let possible = s.types.alternatives(&read);
        assert!(
            possible.contains(&Ty::STRING) && possible.contains(&Ty::NUMBER),
            "{name} {read:?}"
        );
    }
    assert_eq!(s.code.iter().filter(|n| *n == "forward").count(), 1);
}

#[test]
fn named_field_layout_only_visits_applicable_slots() {
    for width in [8, 16, 32, 64, 128, 256] {
        for mixed in [false, true] {
            let mut types = TypeTable::fixture();
            let mut g = Kernel::default();
            let base = g.object();
            let fields: Vec<_> = (0..3 * width)
                .map(|i| {
                    let name = types.intern_name(&format!("field_{i}"));
                    if i < 2 * width {
                        Property::Field(name)
                    } else {
                        Property::Symbol(name)
                    }
                })
                .collect();
            let [item, removed, wild] = [(); 3].map(|_| g.slot());
            g.add(item, Value::scalar(Ty::INT32));
            g.add(removed, Value::scalar(Ty::VOID));
            for &key in &fields[..width] {
                g.data(&types, base, key, Port::Write(item));
            }
            if mixed {
                g.data(&types, base, Property::Item(0), Port::Write(item));
            }
            for i in 0..width {
                let name = types.intern_name(&format!("deleted_{i}"));
                g.access(
                    &types,
                    Object::Local(base),
                    Selector::Absent(Property::Field(name)),
                    Port::Write(removed),
                );
            }
            let indices = g.object();
            for i in 0..width {
                g.data(&types, indices, Property::item(i), Port::Write(item));
            }
            let start = g.rows.probes;
            for i in 0..width {
                let text = types.intern_name(&i.to_string());
                let key = if i % 2 == 0 {
                    Property::item(i)
                } else {
                    Property::Field(text)
                };
                let result = g.slot();
                g.data(
                    &types,
                    indices,
                    Property::Symbol(text),
                    Port::Write(removed),
                );
                for _ in 0..2 {
                    g.data(&types, indices, key, Port::Read(result));
                }
                assert_eq!(g.values(result), [Value::scalar(Ty::INT32)]);
            }
            assert_eq!(g.rows.probes - start, width, "unrelated index visits");
            let mut reads = Vec::new();
            for (i, &key) in fields.iter().enumerate() {
                let slot = g.slot();
                let prior = g.rows.probes;
                g.data(&types, base, key, Port::Read(slot));
                let expected = (i < width).then_some(Value::scalar(Ty::INT32));
                assert_eq!(g.values(slot).as_slice(), expected.as_slice());
                assert!(
                    g.rows.probes - prior <= 1 + usize::from(i < width) + usize::from(mixed),
                    "visited unrelated keys"
                );
                reads.push(slot);
            }
            g.access(
                &types,
                Object::Local(base),
                Selector::Absent(Property::Index),
                Port::Write(removed),
            );
            assert!(g.values(reads[0]).contains(&Value::scalar(Ty::VOID)));
            g.data(&types, base, Property::Any, Port::Write(wild));
            g.read(reads[0], owner(), &types);
            g.wave();
            g.add(wild, Value::scalar(Ty::STRING));
            assert!(g.wave().contains(&Reader(owner(), 0)));
            assert!(g.values(reads[0]).contains(&Value::scalar(Ty::STRING)));
        }
    }
}

#[test]
fn matching_deletions_keep_their_place_among_computed_writes() {
    let mut types = TypeTable::fixture();
    let [x, y] = ["x", "y"].map(|name| Property::Field(types.intern_name(name)));
    let value = Member(Data, x);
    let unknown = Member(Data, Property::Any);
    let absent = Selector::Absent(x);
    for events in [
        [value, unknown, absent],
        [value, absent, unknown],
        [absent, value, unknown],
        [absent, unknown, value],
        [unknown, value, absent],
        [unknown, absent, value],
    ] {
        let mut g = Kernel::default();
        let base = Object::Local(g.object());
        let mut expected = Vec::new();
        for key in events.into_iter().chain([Selector::Absent(y)]) {
            let at = g.slot();
            let v = Value::dynamic(Provenance::Object(g.object()));
            if key != Selector::Absent(y) {
                expected.push(v);
            }
            g.add(at, v);
            g.access(&types, base, key, Port::Write(at));
        }
        let read = g.slot();
        g.access(&types, base, value, Port::Read(read));
        assert_eq!(g.values(read), expected, "{events:?}");
    }
}

#[test]
fn growing_source_sets_deliver_only_changed_members() {
    for n in [8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] {
        let mut g = Kernel::default();
        let slots: Vec<_> = (0..n).map(|_| g.slot()).collect();
        let [receiver, escapes] = [(); 2].map(|_| g.slot());
        let mut keys = Vec::new();
        for i in 0..n {
            let source = slots[(i * 17) % n];
            let key = key_value(Property::item(i));
            keys.push(key);
            g.add(source, key);
            for _ in 0..if i == 0 { n } else { 2 } {
                g.edge(source, receiver);
            }
        }
        assert_eq!(g.values(receiver), keys);
        assert_eq!(g.rows.offers, 2 * n);
        for &source in &slots {
            g.edge(source, receiver);
        }
        assert_eq!(g.rows.offers, 2 * n);
        let late = key_value(Property::item(n));
        g.add(slots[0], late);
        assert_eq!(g.values(receiver).last(), Some(&late));
        g.edge(receiver, escapes);
        for &source in &slots {
            let v = Value::dynamic(Provenance::Object(g.object()));
            g.add(source, v);
        }
        assert_eq!(objects(&g.values(escapes)).len(), n);
        let child = Value::dynamic(Provenance::Object(g.object()));
        assert!(!g.values(escapes).contains(&child));
        g.add(slots[0], child);
        assert!(g.values(escapes).contains(&child));
    }
}

#[test]
fn repeated_calls_preserve_each_binding_without_expanding_the_call_tree() {
    for depth in [1, 4, 8, 12, 32, 128] {
        let mut source = String::from("function f0(x: number[]) { return x; }\n");
        for i in 1..=depth {
            let prev = i - 1;
            source.push_str(&format!(
                "function f{i}(x: number[]) {{ f{prev}(x); return f{prev}(x); }}\n"
            ));
        }
        source.push_str(&format!(
            "const a = [1], b = [2], left = f{depth}(a), right = f{depth}(b);"
        ));
        let s = inspect(&source);
        s.expect(&["left"], &["a"]);
        s.expect(&["right"], &["b"]);
        assert_eq!(s.status.unwrap().plans.len(), depth + 2);
        assert!(s.graph.frames.items.len() <= 1 + 2 * (depth + 1));
    }
    let s = inspect(
        r#"
        function make() { return [1]; }
        function wrap() { return make(); }
        function set(dst: number[][], src: number[]) { dst[0] = src; return dst; }
        const a = wrap(), b = wrap(), x: number[][] = [], y: number[][] = [];
        const p = set(x, a), q = set(y, b), r = set(x, a);
        const first = p[0], second = q[0], again = r[0];
    "#,
    );
    assert_ne!(s.single("a"), s.single("b"));
    s.expect(&["first", "again"], &["a"]);
    s.expect(&["second"], &["b"]);
    s.expect(&["p", "r"], &["x"]);
    s.expect(&["q"], &["y"]);

    let s = inspect(
        r#"
        function identity(x: number[]) { return x; }
        const a = [1], b = [2];
        let x = a;
        const left = identity(x);
        x = b;
        const right = identity(x);
        let y = a;
        const before = [y, y = b];
        const initial = before[0], last = before[1];
        let joined = a;
        if (b.length) joined = b;
        const either = identity(joined);
        function update(x: number[], y: number[]) {
            let shared = x;
            const reset = () => { shared = y; };
            reset();
            return identity(shared);
        }
        const observed = update(a, b);
        let shared = a;
        const reset = () => { shared = b; };
        const beforeCall = shared;
        reset();
        const afterCall = identity(shared);
        function read() { return shared; }
        const fromFunction = read();
    "#,
    );
    s.expect(&["left", "initial"], &["a"]);
    s.expect(&["right", "last"], &["b"]);
    s.expect(&["beforeCall"], &["a"]);
    s.expect(
        &["either", "observed", "afterCall", "fromFunction"],
        &["a", "b"],
    );

    let s = inspect("function rec(x: number[]): number[] { return rec([1]); } const y=rec([2]);");
    assert!(s.status.is_some());
    assert!(s.graph.agenda.pending.is_empty());
    assert!(s.graph.rows.offers > 0);
    assert!(
        s.locals["y"].is_empty(),
        "a cycle cannot invent a return value"
    );
    assert_eq!(s.graph.frames.items.len(), 2);
    assert_eq!(
        s.graph.frames.edges.at(InstanceId(1), 0).unwrap().target,
        InstanceId(1)
    );
    for depth in [1, 8, 32, 128] {
        let mut source = String::from("function f0(x:number){return x+1;}\n");
        for i in 1..=depth {
            let prev = i - 1;
            source.push_str(&format!("function f{i}(x:number):number{{const a={{x}};return f{prev}(a.x+1)+f{prev}(x+2);}}\n"));
        }
        source.push_str(&format!("const result=f{depth}(1);"));
        let s = inspect(&source);
        assert!(s.status.is_some());
        assert_eq!(s.graph.frames.items.len(), depth + 2);
        assert_eq!(s.graph.frames.edges.count(), 2 * depth + 1);
        assert_eq!(s.locals["result"], [Value::scalar(Ty::NUMBER)]);
    }
    let chain = |n, extra| {
        let mut src = String::from("type R={x:number}; function f0(a:R){return a;}\n");
        for i in 1..=n {
            let f = i - 1;
            src.push_str(&format!(
                "function f{i}(a:R){{return {{x:f{f}({{x:a.x+1}}).x+f{f}({{x:a.x+2}}).x}};}}\n"
            ));
        }
        if extra {
            src.push_str("function spare(x:string){return x;} spare('a');\n");
        }
        src.push_str(&format!("const result=f{n}({{x:1}}).x;"));
        let mut s = inspect(&src);
        assert_eq!(s.ty("result"), Ty::NUMBER);
        assert_eq!(s.status.unwrap().plans.len(), n + 2 + usize::from(extra));
        s.graph.frames.items.len() - usize::from(extra)
    };
    for n in [8, 32, 128] {
        let count = chain(n, false);
        assert_eq!(count, chain(n, true));
        assert!(count <= 4 * (n + 1), "{count} applications at depth {n}");
    }
}

#[test]
fn computed_stores_keep_their_receiver_and_report_absence_through_aliases() {
    let mut g = inspect(
        r#"
function write(target:any, key:string, value:any, receiver:any) {
    return Reflect.set(target, key, value, receiver)
}
const source = {}, receiver = {}, alias = receiver, value = {}, other = {};
const changed = write(source, 'x', value, receiver);
const prior = alias.x;
const assigned = (other.x = source);
const before = source.x;
const removed = delete receiver.x;
const after = alias.x;
const untouched = other.x;
const sparse = [,], explicit = [undefined], copy = [...sparse];
const fromHole = sparse[0], fromCopy = copy[0];
const vacant = 0 in sparse, present = 0 in explicit, spread = 0 in copy;
const inherited = 'x' in alias;

"#,
    );
    assert!(!g.read("sparse", Selector::Holes).is_empty());
    assert!(g.read("explicit", Selector::Holes).is_empty());
    assert!(g.read("copy", Selector::Holes).is_empty());
    assert_eq!(g.ty("fromHole"), Ty::VOID);
    assert_eq!(g.ty("fromCopy"), Ty::VOID);
    g.expect(&["prior", "after"], &["value"]);
    g.expect(&["before"], &[]);
    g.expect(&["assigned", "untouched"], &["source"]);
    for key in [
        "changed",
        "removed",
        "vacant",
        "present",
        "spread",
        "inherited",
    ] {
        assert_eq!(g.locals[key], [Value::scalar(Ty::BOOLEAN)]);
    }
    assert!(
        g.locals["after"]
            .iter()
            .any(|v| v.origin == Provenance::Missing)
    );
    assert!(
        g.locals["untouched"]
            .iter()
            .all(|v| v.origin != Provenance::Missing)
    );
}
