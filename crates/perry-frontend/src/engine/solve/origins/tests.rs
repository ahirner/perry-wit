use super::*;

fn inspect<R>(source: &str, check: impl FnOnce(&mut Solver<'_, '_>, InstanceId) -> R) -> R {
    let ctx = Context::new();
    let world = crate::wit::WorldTypes::default();
    let files = Default::default();
    let loaded = crate::modules::load(source, "origins.ts", &files, world.foreign()).unwrap();
    let (mut source, exports) = hir_compat::lower(loaded, "origins.ts", None).unwrap();
    let mut types = TypeTable::new();
    let decls = Declarations::new(
        &ctx,
        &source.declarations.interfaces,
        &source.declarations.type_aliases,
        &source.declarations.imports,
        &source.bodies.classes,
        &world,
        &source.locations,
    )
    .unwrap();
    types.bind_imports(&ctx, &decls);
    let mut index = ModuleIndex::build(
        &ctx,
        &source.bodies,
        &source.declarations,
        &source.locations,
        &decls,
        &mut types,
    );
    let locations = std::mem::take(&mut index.location_types);
    let resources = std::mem::take(&mut source.resources);
    let mut solver = Solver::new(&ctx, &source, &index, locations, &decls, &mut types);
    let (init, _) = solver.seed_roots(exports, resources).unwrap();
    solver.run_worklist().unwrap();
    while solver.settle_empty_storage() {
        solver.run_worklist().unwrap();
    }
    solver.verify_fixed_point().unwrap();
    check(&mut solver, init)
}

fn binding(solver: &Solver<'_, '_>, owner: InstanceId, name: &str) -> Value {
    let body = solver.index.view(solver.instances[owner].template).body;
    let id = body
        .iter()
        .find_map(|stmt| match stmt {
            Stmt::Let {
                id, name: actual, ..
            } if actual == name => Some(*id),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing binding {name}"));
    let local = solver.index.local_idx(id).unwrap();
    solver.facts.values[solver.local_location(owner, local).unwrap()]
}

fn single(origin: Provenance) -> OriginId {
    let Provenance::Known(Members::One(id)) = origin else {
        panic!("expected one origin, got {origin:?}");
    };
    id
}

#[test]
fn overlapping_sets_have_one_key_across_sparse_word_boundaries() {
    let mut facts = Facts::new(IdxVec::default());
    let owner = facts.origins.scopes.push(Scope::default());
    for i in 0..=4096 {
        facts.input(owner, Port::Parameter(i));
    }
    let [a, b, c, d, e] = [0, 31, 32, 63, 4096].map(|i| facts.input(owner, Port::Parameter(i)));
    let g = &mut facts.origins;
    let left = g.union(&[e, c, a]);
    let right = g.union(&[d, c, b]);
    let all = g.join(left, right);
    assert_eq!(all, g.union(&[d, b, e, c, a, b]));
    assert!(g.ids(all).eq([a, b, c, d, e].map(single)));
    assert_eq!(g.union(&[b, c, d]), right);
}

#[test]
fn projections_retain_the_stored_objects_across_replacement() {
    inspect(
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
        |s, owner| {
            let a = binding(s, owner, "a").origin;
            let b = binding(s, owner, "b").origin;
            assert_ne!(a, b);
            assert_eq!(binding(s, owner, "first").origin, a);
            assert_eq!(binding(s, owner, "second").origin, b);
            assert_eq!(binding(s, owner, "old").origin, a);
            assert_eq!(binding(s, owner, "current").origin, b);
            let both = s.facts.origins.join(a, b);
            assert_eq!(binding(s, owner, "beforeJob").origin, a);
            assert_eq!(binding(s, owner, "stable").origin, a);
            for name in ["joined", "conditional", "after", "afterJob"] {
                assert_eq!(binding(s, owner, name).origin, both, "{name}");
            }
            assert_eq!(s.facts.origins.join(b, a), both);
            assert_eq!(s.facts.origins.join(both, a), both);
            let open = s.facts.origins.join(Provenance::UNKNOWN, both);
            assert!(open.is_open());
            assert_eq!(open.members(), both.members());
        },
    );
}

#[test]
fn prototype_lookup_follows_replacements_but_copying_skips_inherited_fields() {
    inspect(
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
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let row = single(origin("row"));
            let graph = &s.facts.origins;
            assert!(graph.ids(origin("inherited")).any(|id| id == row));
            assert!(!graph.ids(origin("own")).any(|id| id == row));
            for name in ["entry", "value"] {
                let read = origin(name);
                assert!(
                    graph.ids(read).any(|id| id == single(origin("data"))),
                    "{name} {read:?}"
                );
                assert!(!graph.ids(read).any(|id| id == row), "{name} {read:?}");
            }
            assert_ne!(origin("proto"), origin("child"));
        },
    );
}

#[test]
fn discarded_calls_rebase_writes_and_returns_together() {
    inspect(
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
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            for name in ["a", "b", "ox", "ow", "tx"] {
                assert!(
                    matches!(origin(name), Provenance::Known(Members::One(_))),
                    "{name}: {:?}",
                    origin(name)
                );
            }
            assert_ne!(origin("a"), origin("b"));
            for name in ["l", "x", "same"] {
                assert_eq!(origin(name), origin("a"), "{name}");
            }
            assert_eq!(origin("r"), origin("b"));
            for name in ["l", "r"] {
                let item = binding(s, owner, name);
                let layout = s
                    .types
                    .array_storage_loc(item.ty)
                    .expect("native nested array");
                assert!(s.types.may_be_undefined(s.facts[layout]));
            }
            assert_eq!(origin("ox"), origin("oy"));
            assert_ne!(origin("ox"), origin("ow"));
            assert_ne!(origin("ox"), origin("tx"));
            assert_eq!(origin("tx"), origin("ty"));
            assert_eq!(origin("saved"), origin("ox"));
            assert_eq!(origin("savedAgain"), origin("tx"));
        },
    );
}

#[test]
fn lexical_bindings_and_recursion_keep_their_callers() {
    inspect(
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
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let (a, b) = (origin("a"), origin("b"));
            assert_eq!(origin("x"), a);
            assert_eq!(origin("y"), b);
            let graph = &s.facts.origins;
            let (l, r) = (origin("l"), origin("r"));
            assert_eq!(graph.ids(l).count(), 2);
            assert_eq!(graph.ids(r).count(), 2);
            assert!(graph.ids(l).all(|id| graph.ids(r).all(|other| other != id)));
            assert_eq!(origin("first"), a);
            assert_eq!(origin("second"), b);
            assert_eq!(origin("right"), b);
            assert_eq!(origin("nestedLeft"), a);
            assert_eq!(origin("nestedRight"), b);
            let (global, left) = (origin("global"), origin("left"));
            let both = s.facts.origins.join(a, b);
            assert_eq!(left, both);
            assert_eq!(global, both);
        },
    );
}

#[test]
fn cyclic_projected_reads_reach_past_the_context_bound() {
    inspect(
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
        |s, owner| {
            let mut expected = Provenance::EMPTY;
            for name in ["a", "b", "c", "d"] {
                expected = s
                    .facts
                    .origins
                    .join(expected, binding(s, owner, name).origin);
            }
            assert_eq!(s.facts.origins.ids(expected).count(), 4);
            assert_eq!(binding(s, owner, "selected").origin, expected);
        },
    );
}

fn check_import_growth(compile: impl FnMut(usize) -> usize) {
    let [small, medium, large] = [4, 8, 16].map(compile);
    // Subtract the fixed cost of loading the runtime. Doubling the number
    // of unrelated reads should double only the additional work.
    assert!(small > 0);
    assert!(
        large.saturating_sub(medium) <= 3 * medium.saturating_sub(small),
        "origin imports at 4, 8 and 16 calls: {small}, {medium}, {large}"
    );
}

#[test]
fn copying_unknown_properties_does_not_make_every_method_recursive() {
    check_import_growth(|width| {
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
        inspect(&source, |solver, _| solver.facts.origins.import_requests)
    });
}

#[test]
fn copying_descriptors_keeps_methods_and_their_aliases_under_the_original_keys() {
    check_import_growth(|width| {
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
  return Object.create(null, descriptors);
}
const obj = copy({execute, saved: execute, map: mapped, then: mapped FIELDS});
const alias = obj.saved(), first = obj.map(), second = obj.then();
console.log(first, second, alias);
"#
        .replace(" FIELDS", &fields);
        inspect(&source, |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            for (to, from) in [("alias", "a"), ("first", "b"), ("second", "b")] {
                assert_eq!(origin(to), Provenance::one(single(origin(from))), "{to}");
            }
            s.facts.origins.import_requests
        })
    });
}

#[test]
fn entry_callbacks_follow_their_own_keys() {
    inspect(
        r#"
const left = [1], right = [2], other = [3];
function keep() { return left; }
function change() { return right; }
function rewrite(source: any) {
  const fields = Object.getOwnPropertyDescriptors(source);
  for (const [key, transform] of Object.entries({saved: x => x, map: x => change})) {
    const field = Object.getOwnPropertyDescriptor(source, key);
    if (field && "value" in field) fields[key] = {...field, value: transform(field.value)};
  }
  return Object.create(null, fields);
}
const obj = rewrite({saved: keep, map: () => other, then: keep});
const alias = obj.saved(), first = obj.map(), second = obj.then();
console.log(alias, first, second);
"#,
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let has = |target, source| {
                s.facts
                    .origins
                    .ids(origin(target))
                    .any(|id| id == single(origin(source)))
            };
            assert!(has("alias", "left") && !has("alias", "right"));
            assert!(has("first", "right") && !has("first", "left"));
            assert!(has("second", "left") && !has("second", "right"));
        },
    );
}

#[test]
fn keyed_allocations_distinguish_the_call_and_the_iteration() {
    inspect(
        r#"
const row = [1], source = {a: row, b: row};
function wrap(value: any) { return {value}; }
function build(input: any) {
  const first: any = {}, second: any = {};
  for (const key of ["a", "b"]) {
    first[key] = wrap(input[key]);
    second[key] = wrap(input[key]);
  }
  return {first, second};
}
const pair = build(source);
const a = pair.first.a, b = pair.first.b, c = pair.second.a, d = pair.second.b;
const left = a.value, right = d.value;
console.log(a, b, c, d, left, right);
"#,
        |s, owner| {
            let origin = |name| single(binding(s, owner, name).origin);
            let instances = ["a", "b", "c", "d"].map(origin);
            assert_eq!(std::collections::HashSet::from(instances).len(), 4);
            assert_eq!(origin("left"), origin("row"));
            assert_eq!(origin("right"), origin("row"));
        },
    );
}

#[test]
fn shared_callbacks_do_not_expand_the_call_tree() {
    let [small, medium, large] = [4, 8, 12].map(|depth| {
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
        inspect(&source, |s, owner| {
            let row = single(binding(s, owner, "row").origin);
            let result = binding(s, owner, "result").origin;
            assert!(s.facts.origins.ids(result).any(|id| id == row));
            s.facts.origins.import_requests
        })
    });
    // Four more levels give sixteen times as many runtime paths.
    assert!(
        large.saturating_sub(medium) <= 3 * medium.saturating_sub(small),
        "origin imports at depths 4, 8 and 12: {small}, {medium}, {large}"
    );
}

#[test]
fn copies_keep_getter_results_separate_by_key() {
    inspect(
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
console.log(first, second, left, right, missing, saved, request, response, other);
"#,
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let aliases = |to, from| {
                let id = single(origin(from));
                s.facts.origins.ids(origin(to)).any(|other| other == id)
            };
            for name in [
                "first", "second", "left", "right", "missing", "saved", "request", "response",
                "other",
            ] {
                assert_eq!(
                    aliases(name, "a"),
                    matches!(name, "first" | "left" | "saved" | "request" | "response"),
                    "{name}"
                );
                assert_eq!(
                    aliases(name, "b"),
                    matches!(name, "second" | "right" | "other"),
                    "{name}"
                );
            }
        },
    );
}

#[test]
fn completion_channels_and_argument_packing_preserve_nested_refs() {
    inspect(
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
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let (a, b) = (origin("a"), origin("b"));
            assert_eq!(origin("rest"), a);
            assert_eq!(origin("fallback"), a);
            assert_eq!(origin("member"), a);
            assert_eq!(origin("saved"), b);
            assert_ne!(origin("copy"), origin("out"));
            assert_eq!(origin("item"), b);
            for (name, expected) in [("promised", a), ("settled", b), ("created", a)] {
                let id = single(origin(name));
                let loc = s.facts.origins.lookup(id, Selector::Fulfilled).unwrap();
                assert_eq!(s.facts.values[loc].origin, expected, "{name}");
            }
        },
    );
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
        inspect(&code, |s, owner| {
            let picks = s
                .instances
                .iter()
                .filter(|inst| s.index.view(inst.template).name == "pick")
                .count();
            assert_eq!(picks, 1);
            let a = binding(s, owner, "a");
            let b = binding(s, owner, "b");
            let fixed = s.types.array(Ty::NUMBER);
            let key = s.argument_key(a.ty, None);
            assert!(s.argument_key(b.ty, None) == key);
            assert!(s.argument_key(fixed, None) != key);
            assert_ne!(a.origin, b.origin);
            assert_eq!(binding(s, owner, "x").origin, a.origin);
            assert_eq!(binding(s, owner, "y").origin, a.origin);
            let root = |v: Value| s.facts.resolve(s.types.array_storage_loc(v.ty).unwrap()).0;
            assert_eq!(root(a), root(b));
            let payload = |v: Value| {
                let id = single(v.origin);
                let loc = s
                    .facts
                    .origins
                    .lookup(id, Member(Data, Property::Element))
                    .unwrap();
                s.facts.values[loc].ty
            };
            assert!(s.types.may_be_undefined(payload(a)));
            assert!(!s.types.may_be_undefined(payload(b)));
        });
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
        inspect(&code, |s, owner| {
            let read = |name| binding(s, owner, name);
            assert_eq!(read("first").origin, read("x").origin);
            assert_eq!(read("second").origin, read("y").origin);
            let layout = s.types.array_storage_loc(read("a").ty).unwrap();
            assert!(s.types.array_storage_loc(s.facts[layout]).is_some());
        });
    }
}

#[test]
fn open_writes_reach_late_children_but_not_unexposed_peers() {
    inspect(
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
        |s, owner| {
            let list = Member(Data, Property::Field(s.types.intern_name("list")));
            let origin = |name| binding(s, owner, name).origin;
            let maybe = origin("maybe");
            assert!(maybe.is_open());
            let graph = &s.facts.origins;
            let object = |name| single(origin(name));
            assert!(graph.ids(maybe).any(|id| id == object("known")));
            for name in ["earlier", "later"] {
                assert!(
                    graph.ids(origin(name)).any(|id| id == object("added")),
                    "{name} {:?}",
                    origin(name)
                );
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
                assert!(graph.objects[object(name)].visibility.exposed(), "{name}");
            }
            assert!(origin("indirect").is_open());
            for name in ["privateBox", "c"] {
                assert!(!graph.objects[object(name)].visibility.exposed(), "{name}");
            }
            let slot = graph.lookup(object("privateBox"), list).unwrap();
            assert_eq!(s.facts.values[slot].origin, origin("c"));
            assert_eq!(origin("untouched"), origin("c"));
            for scope in graph.scopes.iter() {
                let mut output = scope.outputs;
                while let Some(id) = output {
                    let object = &graph.objects[id];
                    assert!(!matches!(object.name, Origin::Alloc(_)));
                    output = object.visibility.next();
                }
            }
        },
    );
}

#[test]
fn an_opaque_arm_keeps_aliases_and_clobbers_future_slots() {
    inspect(
        r#"
const f = Date.now()>0 ? ((v:number[][], unused:number[]) => v) : JSON.parse("null");
const outer: number[][] = [], x = [1];
const returned = f(outer, x);
outer[0] = x;
const item = outer[0];
console.log(returned, item);
"#,
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let graph = &s.facts.origins;
            let returned = origin("returned");
            assert!(returned.is_open());
            assert!(graph.ids(returned).any(|id| id == single(origin("outer"))));
            let x = single(origin("x"));
            assert!(graph.objects[x].visibility.exposed());
            assert!(!graph.ids(returned).any(|id| id == x));
            let item = origin("item");
            assert!(item.is_open());
            assert!(graph.ids(item).any(|id| id == x));
            assert!(s.facts.flags.sparse_arrays());
        },
    );
}

#[test]
fn boxed_arms_return_their_allocations_and_all_possible_captures() {
    inspect(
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
        |s, owner| {
            let graph = &s.facts.origins;
            let origin = |name| binding(s, owner, name).origin;
            for (a, b) in [("first", "second"), ("a", "b")] {
                let left = graph.ids(origin(a)).collect::<Vec<_>>();
                let right = graph.ids(origin(b)).collect::<Vec<_>>();
                assert!(!left.is_empty() && !right.is_empty());
                assert!(
                    left.iter().all(|id| !right.contains(id)),
                    "{a} {left:?} {b} {right:?}"
                );
            }
            for id in graph.ids(origin("pick")) {
                for member in ["selected", "matched"] {
                    assert!(graph.ids(origin(member)).any(|x| x == id), "{member}");
                }
                for member in ["unrelated", "other"] {
                    assert!(!graph.ids(origin(member)).any(|x| x == id), "{member}");
                }
            }
            for result in ["captured", "forwarded"] {
                let captured = binding(s, owner, result).origin;
                for name in ["left", "right"] {
                    let input = single(binding(s, owner, name).origin);
                    assert!(
                        s.facts.origins.ids(captured).any(|id| id == input),
                        "{result} should include {name}"
                    );
                }
            }
            let origin = binding(s, owner, "result").origin;
            assert!(origin.is_open());
            assert!(
                s.facts
                    .origins
                    .ids(origin)
                    .any(|id| s.allocation_layout(id).is_some()),
                "{origin:?}"
            );
        },
    );
}

#[test]
fn substituted_writes_invalidate_later_reads_and_preserve_shared_storage() {
    inspect(
        r#"
function put(box:{list:number[]}, v:number[]):void { box.list=v }
const a=[1], b=[2], box={list:a}
const saved = box.list
put(box, b)
const current = box.list
console.log(saved, current)
"#,
        |s, owner| {
            let a = binding(s, owner, "a");
            let b = binding(s, owner, "b");
            assert_ne!(a.origin, b.origin);
            assert_eq!(binding(s, owner, "saved").origin, a.origin);
            let both = s.facts.origins.join(a.origin, b.origin);
            assert_eq!(binding(s, owner, "current").origin, both);
            let root = |v: Value| s.facts.resolve(s.types.array_storage_loc(v.ty).unwrap()).0;
            assert_eq!(root(a), root(b));
        },
    );
}

#[test]
fn inherited_setter_and_mutual_recursion_share_the_receiver_and_argument() {
    inspect(
        r#"
class Base {
    list: number[] = [];
    set value(v: number[]) { this.list = v; }
}
class Child extends Base {}
function odd(v:number[],n:number):number[] {return n>0 ? even(v,n-1):v}
function even(v:number[],n:number):number[] {return n>0 ? odd(v,n-1):v}
const a=[1], box=new Child(), other=new Child();
box.value=odd(a,5);
const result=box.list, untouched=other.list;
console.log(result,untouched);
"#,
        |s, owner| {
            let origin = |name| binding(s, owner, name).origin;
            let graph = &s.facts.origins;
            let a = single(origin("a"));
            assert!(graph.ids(origin("result")).any(|id| id == a));
            assert!(graph.ids(origin("untouched")).all(|id| id != a));
        },
    )
}

#[test]
fn scalar_reads_follow_the_receiver_without_acquiring_its_identity() {
    inspect(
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
        |s, owner| {
            let value = |name| binding(s, owner, name);
            assert_eq!(value("a").ty, value("b").ty);
            assert_ne!(value("a").origin, value("b").origin);
            for (name, ty) in [("text", Ty::STRING), ("num", Ty::NUMBER)] {
                let read = value(name);
                assert_eq!(s.types.widened(read.ty), ty, "{name}");
                assert_eq!(read.origin.members(), Members::Empty);
            }
            for name in ["before", "after"] {
                let v = value(name);
                let possible = s.types.alternatives(&v.ty);
                assert!(
                    possible.contains(&Ty::STRING) && possible.contains(&Ty::NUMBER),
                    "{name}: {v:?}"
                );
            }
            assert_eq!(
                s.instances
                    .iter()
                    .filter(|i| s.index.view(i.template).name == "forward")
                    .count(),
                1
            );
        },
    );
}
