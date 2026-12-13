use super::*;

fn inspect(source: &str, check: impl FnOnce(&mut Solver<'_, '_>, InstanceId)) {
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
    types.bind_imports(&decls);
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
    check(&mut solver, init);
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

fn single(refs: Refs) -> OriginId {
    let Refs::Known(Members::One(id)) = refs else {
        panic!("expected one origin, got {refs:?}");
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
const box = {list: a}
const old = box.list
box.list = b
const current = box.list
console.log(first, second, old, current)
"#,
        |s, owner| {
            let a = binding(s, owner, "a").refs;
            let b = binding(s, owner, "b").refs;
            assert_ne!(a, b);
            assert_eq!(binding(s, owner, "first").refs, a);
            assert_eq!(binding(s, owner, "second").refs, b);
            let old = binding(s, owner, "old").refs;
            assert!(s.facts.origins.ids(old).any(|id| id == single(a)));
            let both = s.facts.origins.join(a, b);
            assert_eq!(binding(s, owner, "current").refs, both);
            assert_eq!(s.facts.origins.join(b, a), both);
            assert_eq!(s.facts.origins.join(both, a), both);
            let open = s.facts.origins.join(Refs::UNKNOWN, both);
            assert!(open.is_open());
            assert_eq!(open.members(), both.members());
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
            let refs = |name| binding(s, owner, name).refs;
            for name in ["a", "b", "ox", "ow", "tx"] {
                assert!(
                    matches!(refs(name), Refs::Known(Members::One(_))),
                    "{name}: {:?}",
                    refs(name)
                );
            }
            assert_ne!(refs("a"), refs("b"));
            for name in ["l", "x", "same"] {
                assert_eq!(refs(name), refs("a"), "{name}");
            }
            assert_eq!(refs("r"), refs("b"));
            for name in ["l", "r"] {
                let item = binding(s, owner, name);
                let layout = s
                    .types
                    .array_storage_loc(item.ty)
                    .expect("native nested array");
                assert!(s.types.may_be_undefined(s.facts[layout]));
            }
            assert_eq!(refs("ox"), refs("oy"));
            assert_ne!(refs("ox"), refs("ow"));
            assert_ne!(refs("ox"), refs("tx"));
            assert_eq!(refs("tx"), refs("ty"));
            assert_eq!(refs("saved"), refs("ox"));
            assert_eq!(refs("savedAgain"), refs("tx"));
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
  const read = () => saved;
  const write = (value: number[]) => { saved = value };
  return {read, write};
}
function pass(x: number[], n: number): number[] {
  return n > 0 ? pass(x, n-1) : x;
}
function make(n: number): {list:number[]} {
  return n > 0 ? make(n - 1) : {list:[n]};
}
const pair = makePair(a), other = makePair(b);
const x = pass(a, 2), y = pass(b, 1);
const l = make(3).list, r = make(2).list;
pair.write(b); publish(b);
const left = pair.read(), right = other.read(), global = shared;
console.log(x, y, l, r, left, right, global);
"#,
        |s, owner| {
            let refs = |name| binding(s, owner, name).refs;
            let (a, b) = (refs("a"), refs("b"));
            assert_eq!(refs("x"), a);
            assert_eq!(refs("y"), b);
            let graph = &s.facts.origins;
            let (l, r) = (refs("l"), refs("r"));
            assert_eq!(graph.ids(l).count(), 2);
            assert_eq!(graph.ids(r).count(), 2);
            assert!(graph.ids(l).all(|id| graph.ids(r).all(|other| other != id)));
            assert_eq!(refs("right"), b);
            let (global, left) = (refs("global"), refs("left"));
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
            let mut expected = Refs::EMPTY;
            for name in ["a", "b", "c", "d"] {
                expected = s.facts.origins.join(expected, binding(s, owner, name).refs);
            }
            assert_eq!(s.facts.origins.ids(expected).count(), 4);
            assert_eq!(binding(s, owner, "selected").refs, expected);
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
            let refs = |name| binding(s, owner, name).refs;
            let (a, b) = (refs("a"), refs("b"));
            assert_eq!(refs("rest"), a);
            assert_eq!(refs("fallback"), a);
            assert_eq!(refs("member"), a);
            assert_eq!(refs("saved"), b);
            assert_ne!(refs("copy"), refs("out"));
            assert_eq!(refs("item"), b);
            for (name, expected) in [("promised", a), ("settled", b), ("created", a)] {
                let id = single(refs(name));
                let loc = s.facts.origins.lookup(id, Selector::Fulfilled).unwrap();
                assert_eq!(s.facts.values[loc].refs, expected, "{name}");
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
            assert_ne!(a.refs, b.refs);
            assert_eq!(binding(s, owner, "x").refs, a.refs);
            assert_eq!(binding(s, owner, "y").refs, a.refs);
            let root = |v: Value| s.facts.resolve(s.types.array_storage_loc(v.ty).unwrap()).0;
            assert_eq!(root(a), root(b));
            let payload = |v: Value| {
                let id = single(v.refs);
                let loc = s.facts.origins.lookup(id, Selector::Element).unwrap();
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
            assert_eq!(read("first").refs, read("x").refs);
            assert_eq!(read("second").refs, read("y").refs);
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
const earlier = known.list, later = child.list, untouched = privateBox.list;
console.log(earlier.length, later.length, untouched.length);
"#,
        |s, owner| {
            let refs = |name| binding(s, owner, name).refs;
            let maybe = refs("maybe");
            assert!(maybe.is_open());
            let graph = &s.facts.origins;
            let object = |name| single(refs(name));
            assert!(graph.ids(maybe).any(|id| id == object("known")));
            for name in ["earlier", "later"] {
                assert!(
                    graph.ids(refs(name)).any(|id| id == object("added")),
                    "{name} {:?}",
                    refs(name)
                );
            }
            assert!(graph.objects[object("child")].visibility.exposed());
            assert!(!graph.objects[object("privateBox")].visibility.exposed());
            assert_eq!(refs("untouched"), refs("c"));
        },
    );
}

#[test]
fn an_opaque_arm_keeps_aliases_and_clobbers_future_slots() {
    inspect(
        r#"
const f = Date.now()>0 ? ((v:number[][]) => v) : JSON.parse("null");
const outer: number[][] = [], x = [1];
const returned = f(outer);
outer[0] = x;
const item = outer[0];
console.log(returned, item);
"#,
        |s, owner| {
            let refs = |name| binding(s, owner, name).refs;
            let graph = &s.facts.origins;
            let returned = refs("returned");
            assert!(returned.is_open());
            assert!(graph.ids(returned).any(|id| id == single(refs("outer"))));
            let item = refs("item");
            assert!(item.is_open());
            assert!(graph.ids(item).any(|id| id == single(refs("x"))));
            assert!(s.sparse_writes);
        },
    );
}

#[test]
fn a_boxed_guest_arm_can_return_an_independent_allocation() {
    inspect(
        r#"
const f = Date.now()>0 ? (() => [42]) : JSON.parse("null");
const result = f();
console.log(result);
"#,
        |s, owner| {
            let refs = binding(s, owner, "result").refs;
            assert!(refs.is_open());
            assert!(
                s.facts
                    .origins
                    .ids(refs)
                    .any(|id| s.allocation_layout(id).is_some()),
                "{refs:?}"
            );
        },
    );
}

#[test]
fn discarded_writes_wake_existing_reads_in_either_discovery_order() {
    for sequence in [
        "const saved = box.list; put(box, b);",
        "put(box, b); const saved = box.list;",
    ] {
        inspect(
            &format!(
                r#"
function put(box:{{list:number[]}}, v:number[]):void {{ box.list=v }}
const a=[1], b=[2], box={{list:a}};
{sequence}
console.log(saved)
"#
            ),
            |s, owner| {
                let a = binding(s, owner, "a");
                let b = binding(s, owner, "b");
                assert_ne!(a.refs, b.refs);
                let both = s.facts.origins.join(a.refs, b.refs);
                assert_eq!(binding(s, owner, "saved").refs, both);
                let root = |v: Value| s.facts.resolve(s.types.array_storage_loc(v.ty).unwrap()).0;
                assert_eq!(root(a), root(b));
            },
        );
    }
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
            let refs = |name| binding(s, owner, name).refs;
            let graph = &s.facts.origins;
            let a = single(refs("a"));
            assert!(graph.ids(refs("result")).any(|id| id == a));
            assert!(graph.ids(refs("untouched")).all(|id| id != a));
        },
    )
}
