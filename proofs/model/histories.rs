use super::language::*;
use super::jobs::*;
use super::physical::*;
use crate::simulation::*;
use vstd::prelude::*;

verus! {

pub type History = Seq<Input>;
pub type Machine = Transition<State>;

pub open spec fn guest(p: Source) -> Machine {
    |s: State, x: Input| Some(source(p, s, x))
}

pub open spec fn compiled(m: Mir, l: Layout) -> Machine {
    |s: State, x: Input| slot_step(m, l, s, x)
}

pub open spec fn logical(m: Mir) -> Machine {
    |s: State, x: Input| Some(mir_step(m, s, x))
}

pub open spec fn system(h: Header, run: Machine) -> System<State> {
    System {
        start: initial(h),
        header: h,
        step: run,
        observe: |s: State| observe(s),
    }
}

pub open spec fn replay(h: Header, run: Machine, xs: History) -> Option<Step> {
    execute(system(h, run), xs)
}

// Boundary events and published handles use source FunctionId and Cell indices.
// Renumbering them at the boundary needs a value relation across histories.
pub open spec fn agrees_at<T>(p: Source, target: System<T>, xs: History) -> bool {
    replay(p.header, guest(p), xs) matches Some((e, a)) ==>
        execute(target, xs) matches Some((d, b)) && d == e && (target.observe)(b) == observe(a)
}

pub open spec fn storage(p: Source, l: Layout) -> System<State> {
    system(p.header, compiled(lower(p), l))
}

pub open spec fn agrees(p: Source, l: Layout, xs: History) -> bool {
    agrees_at(p, storage(p, l), xs)
}

pub open spec fn same(h: Header) -> Relation<State, State> {
    |a: State, b: State| a == b && valid(a, h.signatures)
}

pub proof fn structural_pass(p: Source)
    requires typed(p)
    ensures simulates(system(p.header, guest(p)), system(p.header, logical(lower(p))), same(p.header))
{
    start(p);
    let h = p.header;
    let f = system(h, guest(p));
    let g = system(h, logical(lower(p)));
    assert forall |a: State, b: State, x: Input| same(h)(a, b) implies
        #[trigger] advances(f, g, same(h), a, b, x) by {
        if legal(h, a, x) {
            preservation(p, a, x);
            if x is Run {
                assert(a.ready[0].valid(h.signatures.at(a.store)));
                block_lowering(p, a.ready[0], a.heap, a.issued, a.store, a.functions);
            }
            assert(mir_step(lower(p), b, x) == source(p, a, x));
        }
    }
}

pub proof fn physical_pass(m: Mir)
    requires well_formed(m)
    ensures simulates(system(m.header, logical(m)),
        system(m.header, compiled(m, general(m.header.regions))), same(m.header))
{
    let h = m.header;
    let f = system(h, logical(m));
    let g = system(h, compiled(m, general(h.regions)));
    assert(initial(h).ready[0] == h.initial);
    assert forall |a: State, b: State, x: Input| same(h)(a, b) implies
        #[trigger] advances(f, g, same(h), a, b, x) by {
        if legal(h, a, x) { faithful_step(m, a, x); }
    }
}

pub proof fn history(p: Source, xs: History)
    requires typed(p)
    ensures
        replay(p.header, guest(p), xs) matches Some((_, s)) ==> valid(s, p.header.signatures),
        replay(p.header, guest(p), xs) ==
            replay(p.header, compiled(lower(p), general(p.header.regions)), xs)
{
    let h = p.header;
    let f = system(h, guest(p));
    let g = system(h, logical(lower(p)));
    let t = system(h, compiled(lower(p), general(h.regions)));
    typed_lowering(p);
    structural_pass(p);
    physical_pass(lower(p));
    compose(f, g, t, same(h), same(h));
    histories(f, t, chain(same(h), same(h)), xs);
    if let Some((_, a)) = execute(f, xs) {
        let b = execute(t, xs).unwrap().1;
        let mid = choose |s: State| #[trigger] same(h)(a, s) && same(h)(s, b);
    }
}

pub proof fn inhabited(p: Source)
    requires typed(p)
    ensures refines(p, storage(p, general(p.header.regions)))
{
    assert forall |xs: History| #[trigger] agrees_at(p, storage(p, general(p.header.regions)), xs) by {
        history(p, xs);
    }
}

pub open spec fn refines<T>(p: Source, t: System<T>) -> bool {
    t.header == p.header && forall |xs: History| #[trigger] agrees_at(p, t, xs)
}

pub open spec fn available<T>(t: System<T>, s: T, x: Input) -> bool {
    t.accepts(s, x) && (t.step)(s, x) is Some
}

pub open spec fn can_call<T>(t: System<T>, s: T, i: nat) -> bool {
    exists |v: Data| #[trigger] available(t, s, Input::Call(i, v))
}

pub open spec fn progress_at<T>(t: System<T>, xs: History) -> bool {
    execute(t, xs) matches Some((_, s)) ==> match (t.observe)(s).status {
        Status::Active => available(t, s, Input::Run),
        Status::Waiting => exists |id: nat, ok: bool, v: Atom|
            #[trigger] available(t, s, Input::Complete(id, ok, v)),
        Status::Idle => forall |i: nat| i < t.header.exports.len() ==> #[trigger] can_call(t, s, i),
    }
}

pub proof fn same_protocol<T>(p: Source, t: System<T>, xs: History)
    requires refines(p, t)
    ensures
        replay(p.header, guest(p), xs) is Some <==> execute(t, xs) is Some,
        agrees_at(p, t, xs)
    decreases xs.len()
{
    reveal(execute);
    if xs.len() > 0 { same_protocol(p, t, xs.drop_last()); }
}

pub proof fn target_progress<T>(p: Source, t: System<T>, xs: History)
    requires typed(p), refines(p, t)
    ensures progress_at(t, xs)
{
    same_protocol(p, t, xs);
    if let Some((_, s)) = execute(t, xs) {
        let a = replay(p.header, guest(p), xs).unwrap().1;
        progress(p.header, a);
        assert forall |x: Input| legal(p.header, a, x) implies #[trigger] available(t, s, x) by {
            reveal(execute);
            let more = xs.push(x);
            assert(more.last() == x && more.drop_last() =~= xs);
            assert(agrees_at(p, t, more));
        }
        match status(a) {
            Status::Waiting => {
                let (id, ok, v) = choose |id: nat, ok: bool, v: Atom|
                    #[trigger] legal(p.header, a, Input::Complete(id, ok, v));
                assert(available(t, s, Input::Complete(id, ok, v)));
            },
            Status::Idle => {
                assert forall |i: nat| i < p.header.exports.len() implies #[trigger] can_call(t, s, i) by {
                    callable(p.header, a, i);
                    let v = choose |v: Data| #[trigger] legal(p.header, a, Input::Call(i, v));
                    assert(available(t, s, Input::Call(i, v)));
                }
            },
            _ => (),
        }
    }
}

pub open spec fn trace<T>(sys: System<T>, xs: History) -> Seq<Option<(Event, Observation)>> {
    Seq::new(xs.len() + 1, |i: int| match execute(sys, xs.take(i)) {
        Some((e, s)) => Some((e, (sys.observe)(s))),
        None => None,
    })
}

pub proof fn all_prefixes<T>(p: Source, t: System<T>, xs: History)
    requires refines(p, t)
    ensures trace(system(p.header, guest(p)), xs) == trace(t, xs)
{
    let a = trace(system(p.header, guest(p)), xs);
    let b = trace(t, xs);
    assert forall |i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        same_protocol(p, t, xs.take(i));
    }
    assert(a =~= b);
}

pub open spec fn retained(h: Header, run: Machine, xs: History, k: int) -> bool {
    0 <= k <= xs.len() ==> (replay(h, run, xs) matches Some((_, end)) ==>
        (replay(h, run, xs.take(k)) matches Some((_, earlier))
            && assigned(end.store, h.regions) && extends(earlier.store, end.store)
            && extends(earlier.functions, end.functions)
            && earlier.published.subset_of(end.published)))
}

pub proof fn source_growth(p: Source, xs: History, k: int)
    requires typed(p), 0 <= k <= xs.len()
    ensures retained(p.header, guest(p), xs, k)
    decreases xs.len()
{
    let h = p.header;
    let run = guest(p);
    if k == xs.len() {
        let placed = |s: State| assigned(s.store, h.regions);
        assert forall |s: State, x: Input| valid(s, h.signatures) && placed(s) && legal(h, s, x)
            implies #[trigger] placed(source(p, s, x).1) by {
            preservation(p, s, x);
        }
        crate::analysis::reachable(p, placed, xs);
        assert(xs.take(k) =~= xs);
    } else {
        reveal(execute);
        let pre = xs.drop_last();
        source_growth(p, pre, k);
        assert(pre.take(k) =~= xs.take(k));
        if let Some((_, s)) = replay(h, run, pre) {
            if legal(h, s, xs.last()) {
                history(p, pre);
                preservation(p, s, xs.last());
                let earlier = replay(h, run, pre.take(k)).unwrap().1;
                let t = source(p, s, xs.last()).1;
                crate::allocation::transitive(earlier.store, s.store, t.store);
                crate::allocation::transitive(earlier.functions, s.functions, t.functions);
            }
        }
    }
}

pub open spec fn compares<T>(t: System<T>, xs: History, a: FunctionId, b: FunctionId) -> bool {
    let before = execute(t, xs);
    let after = execute(t, xs.push(Input::Same(a, b)));
    &&& after is Some <==> (before matches Some((_, s)) && {
        let o = (t.observe)(s);
        o.status == Status::Idle && o.published.contains(a) && o.published.contains(b)
    })
    &&& after matches Some((e, u)) ==> before matches Some((_, s))
        && (t.observe)(u) == (t.observe)(s) && e == Event::Return(Data::Atom(Atom::Bool(a == b)))
}

pub proof fn comparisons<T>(p: Source, t: System<T>, xs: History, a: FunctionId, b: FunctionId)
    requires refines(p, t)
    ensures compares(t, xs, a, b)
{
    let next = xs.push(Input::Same(a, b));
    same_protocol(p, t, xs);
    same_protocol(p, t, next);
    reveal(execute);
    assert(next.last() == Input::Same(a, b) && next.drop_last() =~= xs);
}

}
