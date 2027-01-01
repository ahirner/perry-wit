use super::structure::*;
use super::language::*;
use super::jobs::*;
use super::histories::*;
use super::physical::*;
use super::optimal::*;
use super::numbers::{Integer, Width};
use super::simulation::{System, advances, histories, simulates};
use vstd::prelude::*;

mod values;
mod replayed;
mod make_counter;
mod storage;
mod scheduling;
mod interference;

verus! {

spec fn cell() -> Cell { Cell { identity: 0 } }
spec fn shared() -> Binding { Binding { region: 0, domain: ISet::full() } }
spec fn restricted() -> Binding {
    Binding { region: 0, domain: integer(Integer { width: Width::W8, signed: false }) }
}
spec fn at(pc: nat) -> Closure { Closure { pc, env: seq![cell()] } }
spec fn atom(x: Atom) -> Data { Data::Atom(x) }
spec fn literal(x: Atom) -> Term<Atom> { Term::Literal(atom(x)) }
spec fn get(k: nat) -> Term<Atom> { Term::Get(k, Box::new(Term::Input)) }
spec fn block(operand: Term<Atom>, action: Action) -> Block<Term<Atom>> {
    Block { operand, action }
}
spec fn script(code: Seq<Block<Term<Atom>>>, exports: Seq<Closure>) -> Source {
    Program {
        header: Header {
            signatures: Context {
                code: Seq::new(code.len(), |_: int| Signature { captures: seq![shared()], arg: Shape::Atom }),
                store: seq![shared(), restricted()],
            },
            host: Host {
                arguments: |_: nat| ISet::full(),
                results: |_: bool| ISet::full(),
                aliases: Set::empty(),
            },
            initial: at(0).bind(atom(Atom::Null)), exports, regions: 1,
        },
        code,
    }
}

proof fn entry(p: Source)
    requires
        p == script(p.code, p.header.exports), p.code.len() > 0,
        forall |i: int| 0 <= i < p.header.exports.len() ==>
            (#[trigger] p.header.exports[i]).pc < p.code.len() && p.header.exports[i].env == seq![cell()]
    ensures interface(p.header)
{
    let h = p.header;
    assert(h.signatures.store[0] == shared());
    assert(h.signatures.store[1] == restricted());
    assert(completion(h, true, Atom::Null));
    assert forall |i: nat| i < h.exports.len() implies #[trigger] callable_export(h, i) by {
        assert(h.exports[i as int].env == seq![cell()]);
        assert(argument(h, i, atom(Atom::Null)));
    }
}

proof fn names_become_slots(j: Job, h: Heap)
    ensures ({
        let shape = Shape::Field(0, Box::new(j.arg.shape()), Box::new(fields(j.call.env.len(), 1)));
        &&& get(0).eval(j.frame(h)) == j.arg && get(0).typed(shape) && get(0).output(shape) == j.arg.shape()
        &&& forall |k: nat| #![trigger get(k)] 1 <= k <= j.call.env.len() ==> get(k).typed(shape) && get(k).output(shape) == Shape::Atom
            && get(k).eval(j.frame(h)) == atom(j.call.env[k - 1].read(h))
    })
{
    let xs = j.captures(h);
    tuple_shape(xs, 1);
    reveal_with_fuel(Term::<_>::eval, 2);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Term::<_>::output, 2);
    assert forall |k: nat| 1 <= k <= xs.len() implies
        #[trigger] get(k).typed(j.frame(h).shape()) && get(k).output(j.frame(h).shape()) == Shape::Atom
            && get(k).eval(j.frame(h)) == atom(j.call.env[k - 1].read(h)) by {
        crate::schemes::position(xs, 1, k - 1);
    }
}

proof fn last_step(h: Header, run: Machine, xs: History, x: Input, a: Step)
    requires replay(h, run, xs) == Some(a), legal(h, a.1, x)
    ensures replay(h, run, xs.push(x)) == run(a.1, x)
{
    reveal(crate::simulation::execute);
    assert(xs.push(x).drop_last() =~= xs);
    assert(xs.push(x).last() == x);
}

spec fn stored(x: int, q: Seq<Job>) -> State {
    State {
        store: seq![shared(), restricted()], functions: Seq::empty(), published: Set::empty(),
        heap: Heap::empty().insert(cell(), big(x)), ready: q, issued: 0, pending: Map::empty(),
    }
}

proof fn initialized(h: Header, run: Machine)
    ensures replay(h, run, Seq::empty()) == Some((Event::Silent, initial(h)))
{ reveal(crate::simulation::execute); }

spec fn spinning() -> Source {
    script(seq![block(get(0), Action::Transfer(Dest::Local(0)))], Seq::empty())
}

proof fn unbounded_execution(n: nat)
    ensures ({
        let p = spinning();
        let runs = Seq::new(n, |_: int| Input::Run);
        &&& typed(p)
        &&& replay(p.header, guest(p), runs) == Some((Event::Silent, initial(p.header)))
        &&& replay(p.header, compiled(lower(p), layout(p)), runs) matches Some(t)
            && status(t.1) == Status::Active && t.0 == Event::Silent
    })
    decreases n
{
    let p = spinning();
    let h = p.header;
    let ctx = h.signatures;
    entry(p);
    let s = initial(h);
    let r = guest(p);
    let runs = Seq::new(n, |_: int| Input::Run);
    assert(p.code[0] == block(get(0), Action::Transfer(Dest::Local(0))));
    names_become_slots(h.initial, s.heap);
    assert(typed_block(p, 0)) by {
        let b = p.code[0];
        assert forall |j: Job, heap: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == 0 && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(heap, live) implies
            links(#[trigger] b.action.effect(j.call.env, heap, b.operand.eval(j.frame(heap)), id, live, objects),
                ctx.at(live), 1, objects) by {
            names_become_slots(j, heap);
        }
    }
    assert(typed(p));
    if n == 0 {
        assert(runs =~= Seq::<Input>::empty());
        initialized(h, r);
    } else {
        unbounded_execution((n - 1) as nat);
        let pre = Seq::new((n - 1) as nat, |_: int| Input::Run);
        assert(runs =~= pre.push(Input::Run));
        last_step(h, r, pre, Input::Run, (Event::Silent, s));
        assert(s.ready[0] == h.initial);
        assert(source(p, s, Input::Run).1.ready =~= s.ready);
    }
    module(p);
    assert(agrees(p, layout(p), runs));
}

// Rank the load and jump separately. The stateless loop skips the load but must still jump.
spec fn loops() -> Connector<bool, ()> {
    Connector {
        build: |runs: bool| System {
            header: spinning().header,
            start: (),
            observe: |_: ()| Observation {
                status: Status::Active, pending: Set::empty(), published: Set::empty(),
            },
            step: |_: (), _: Input| if runs { Some((Event::Silent, ())) } else { None },
        },
        dimensions: 2,
        ranks: |runs: bool| seq![0nat, if runs { 1nat } else { 0nat }],
    }
}

proof fn stateless_loop()
    ensures
        loops().dimensions != spinning().header.regions,
        loops().select(spinning()), !loops().eligible(spinning(), false),
        !slots(spinning()).eligible(spinning(), Seq::empty())
{
    let p = spinning();
    let f = system(p.header, guest(p));
    let g = loops().target(p, true);
    let rel = |a: State, _: ()| a == f.start;
    unbounded_execution(0);
    module(p);
    assert forall |a: State, b: ()| #[trigger] rel(a, b) implies (f.observe)(a) == (g.observe)(b) by {}
    assert forall |a: State, b: (), x: Input| rel(a, b) implies #[trigger] advances(f, g, rel, a, b, x) by {
        if legal(p.header, a, x) {
            assert(a.ready[0] == p.header.initial);
            names_become_slots(a.ready[0], a.heap);
            assert(source(p, a, x).1.ready =~= a.ready);
        }
    }
    assert(simulates(f, g, rel));
    assert forall |xs: History| #[trigger] agrees_at(p, g, xs) by { histories(f, g, rel, xs); }
    loops().module(p, true);
    let stalled = loops().target(p, false);
    if loops().eligible(p, false) {
        target_progress(p, stalled, Seq::empty());
        reveal(crate::simulation::execute);
        assert(!available(stalled, (), Input::Run));
    }
}

pub proof fn acceptance() {
    stateless_loop();
    values::acceptance();
    crate::demand::unused_field();
    make_counter::acceptance();
    replayed::acceptance();
    scheduling::reactions_after_write();
    interference::acceptance();
    crate::observation::sign_of_zero();
    crate::observation::rounding();
    storage::acceptance();
}

}
