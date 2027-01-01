use crate::jobs::{Input, Observation, permitted};
use crate::language::{Event, Header};
use vstd::prelude::*;

verus! {

pub type Relation<A, B> = spec_fn(A, B) -> bool;
pub type Transition<S> = spec_fn(S, Input) -> Option<(Event, S)>;

#[verifier::reject_recursive_types(S)]
pub struct System<S> {
    pub start: S,
    pub header: Header,
    pub step: Transition<S>,
    pub observe: spec_fn(S) -> Observation,
}

impl<S> System<S> {
    pub open spec fn accepts(self, s: S, x: Input) -> bool {
        permitted(self.header, (self.observe)(s), x)
    }
}

#[verifier::opaque]
pub open spec fn execute<S>(m: System<S>, xs: Seq<Input>) -> Option<(Event, S)>
    decreases xs.len()
{
    if xs.len() == 0 { Some((Event::Silent, m.start)) }
    else {
        match execute(m, xs.drop_last()) {
            Some((_, s)) if m.accepts(s, xs.last()) => (m.step)(s, xs.last()),
            _ => None,
        }
    }
}

// Lockstep includes every Run, even when its event is Silent. Connectors that
// split or fuse steps need a stuttering simulation that preserves divergence.
pub open spec fn advances<A, B>(f: System<A>, g: System<B>, r: Relation<A, B>,
    a: A, b: B, x: Input) -> bool
{
    &&& f.accepts(a, x) == g.accepts(b, x)
    &&& f.accepts(a, x) ==> match ((f.step)(a, x), (g.step)(b, x)) {
        (Some((e, u)), Some((d, v))) => e == d && r(u, v),
        _ => false,
    }
}

pub open spec fn simulates<A, B>(f: System<A>, g: System<B>, r: Relation<A, B>) -> bool {
    &&& r(f.start, g.start)
    &&& forall |a: A, b: B| #[trigger] r(a, b) ==> (f.observe)(a) == (g.observe)(b)
    &&& forall |a: A, b: B, x: Input| r(a, b) ==> #[trigger] advances(f, g, r, a, b, x)
}

pub open spec fn chain<A, B, C>(r: Relation<A, B>, t: Relation<B, C>) -> Relation<A, C> {
    |a: A, c: C| exists |b: B| #[trigger] r(a, b) && t(b, c)
}

pub proof fn compose<A, B, C>(f: System<A>, g: System<B>, h: System<C>,
    r: Relation<A, B>, t: Relation<B, C>)
    requires simulates(f, g, r), simulates(g, h, t)
    ensures simulates(f, h, chain(r, t))
{
    let both = chain(r, t);
    assert(both(f.start, h.start));
    assert forall |a: A, c: C| #[trigger] both(a, c) implies (f.observe)(a) == (h.observe)(c) by {
        let b = choose |b: B| #[trigger] r(a, b) && t(b, c);
    }
    assert forall |a: A, c: C, x: Input| both(a, c) implies
        #[trigger] advances(f, h, both, a, c, x) by {
        let b = choose |b: B| #[trigger] r(a, b) && t(b, c);
        assert(advances(f, g, r, a, b, x));
        assert(advances(g, h, t, b, c, x));
        if f.accepts(a, x) {
            let u = (f.step)(a, x).unwrap().1;
            let v = (g.step)(b, x).unwrap().1;
            let w = (h.step)(c, x).unwrap().1;
            assert(r(u, v) && t(v, w));
            assert(both(u, w));
        }
    }
}

pub proof fn histories<A, B>(f: System<A>, g: System<B>, r: Relation<A, B>, xs: Seq<Input>)
    requires simulates(f, g, r)
    ensures
        execute(f, xs) is Some <==> execute(g, xs) is Some,
        execute(f, xs) matches Some((e, a)) ==> execute(g, xs) matches Some((d, b))
            && e == d && r(a, b) && (f.observe)(a) == (g.observe)(b)
    decreases xs.len()
{
    reveal(execute);
    if xs.len() > 0 {
        let pre = xs.drop_last();
        histories(f, g, r, pre);
        if let Some((_, a)) = execute(f, pre) {
            let b = execute(g, pre).unwrap().1;
            assert(advances(f, g, r, a, b, xs.last()));
        }
    }
}

}
