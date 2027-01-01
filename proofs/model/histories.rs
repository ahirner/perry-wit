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
    |s: State, x: Input| target(m, l, s, x)
}

pub open spec fn logical(m: Mir) -> Machine {
    |s: State, x: Input| Some(mir_step(m, s, x))
}

pub open spec fn system(h: Header, run: Machine) -> System<State> {
    System {
        start: initial(h),
        accepts: |s: State, x: Input| legal(h, s, x),
        step: run,
        observe: |s: State| (status(s), s.pending.dom()),
    }
}

pub open spec fn replay(h: Header, run: Machine, xs: History) -> Option<Step> {
    execute(system(h, run), xs)
}

pub open spec fn seen(h: Header, a: Step, b: Step) -> bool {
    &&& a.0 == b.0
    &&& a.1.store == b.1.store
    &&& a.1.functions == b.1.functions
    &&& a.1.published == b.1.published
    &&& status(a.1) == status(b.1)
    &&& a.1.pending.dom() == b.1.pending.dom()
    &&& valid(b.1, h.signatures)
}

pub open spec fn agrees(p: Source, l: Layout, xs: History) -> bool {
    let a = replay(p.header, guest(p), xs);
    let b = replay(p.header, compiled(lower(p), l), xs);
    a matches Some(s) ==> b matches Some(t) && seen(p.header, s, t)
}

pub open spec fn eligible(p: Source, l: Layout) -> bool {
    l.len() == p.header.regions && forall |xs: History| #[trigger] agrees(p, l, xs)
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
    ensures eligible(p, general(p.header.regions))
{
    assert forall |xs: History| #[trigger] agrees(p, general(p.header.regions), xs) by {
        history(p, xs);
    }
}

pub proof fn continuation(p: Source, l: Layout, xs: History, a: Step, x: Input)
    requires
        typed(p), eligible(p, l), replay(p.header, guest(p), xs) == Some(a),
        legal(p.header, a.1, x)
    ensures
        replay(p.header, compiled(lower(p), l), xs) matches Some(b) && legal(p.header, b.1, x),
        replay(p.header, compiled(lower(p), l), xs.push(x)) matches Some(t)
            && seen(p.header, source(p, a.1, x), t)
{
    let h = p.header;
    reveal(execute);
    let more = xs.push(x);
    assert(agrees(p, l, xs));
    assert(more.drop_last() =~= xs);
    assert(more.last() == x);
    assert(replay(h, guest(p), more) == Some(source(p, a.1, x)));
    assert(agrees(p, l, more));
}

pub proof fn same_protocol(p: Source, l: Layout, xs: History, input: Input)
    requires typed(p), eligible(p, l)
    ensures ({
        let a = replay(p.header, guest(p), xs);
        let b = replay(p.header, compiled(lower(p), l), xs);
        &&& a is Some <==> b is Some
        &&& a matches Some(s) ==> b matches Some(t)
            && (legal(p.header, s.1, input) <==> legal(p.header, t.1, input))
    })
    decreases xs.len()
{
    assert(agrees(p, l, xs));
    reveal(execute);
    if xs.len() > 0 {
        same_protocol(p, l, xs.drop_last(), xs.last());
        assert(agrees(p, l, xs.drop_last()));
    }
}

pub open spec fn trace(h: Header, run: Machine, xs: History) -> Seq<Option<(Event, Status)>> {
    Seq::new(xs.len() + 1, |i: int| match replay(h, run, xs.take(i)) {
        Some((e, s)) => Some((e, status(s))),
        None => None,
    })
}

pub proof fn all_prefixes(p: Source, l: Layout, xs: History)
    requires typed(p), eligible(p, l)
    ensures trace(p.header, guest(p), xs) == trace(p.header, compiled(lower(p), l), xs)
{
    let a = trace(p.header, guest(p), xs);
    let b = trace(p.header, compiled(lower(p), l), xs);
    assert forall |i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        same_protocol(p, l, xs.take(i), Input::Run);
        assert(agrees(p, l, xs.take(i)));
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

proof fn source_growth(p: Source, xs: History, k: int)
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

pub proof fn frame_preservation(p: Source, l: Layout, xs: History, k: int)
    requires typed(p), eligible(p, l)
    ensures
        retained(p.header, guest(p), xs, k),
        retained(p.header, compiled(lower(p), l), xs, k)
{
    if 0 <= k <= xs.len() {
        source_growth(p, xs, k);
        same_protocol(p, l, xs, Input::Run);
        assert(agrees(p, l, xs));
        assert(agrees(p, l, xs.take(k)));
    }
}

pub open spec fn compares(h: Header, run: Machine, xs: History, a: FunctionId, b: FunctionId) -> bool {
    let before = replay(h, run, xs);
    let after = replay(h, run, xs.push(Input::Same(a, b)));
    &&& after is Some <==> (before matches Some((_, s)) && status(s) == Status::Idle
        && s.published.contains(a) && s.published.contains(b))
    &&& after matches Some((e, t)) ==> before matches Some((_, s)) && t == s
        && e == Event::Return(Data::Atom(Atom::Bool(a == b)))
}

pub proof fn comparisons(p: Source, l: Layout, xs: History, a: FunctionId, b: FunctionId)
    ensures compares(p.header, guest(p), xs, a, b),
        compares(p.header, compiled(lower(p), l), xs, a, b)
{
    reveal(execute);
    let next = xs.push(Input::Same(a, b));
    assert(next.last() == Input::Same(a, b) && next.drop_last() =~= xs);
}

}
