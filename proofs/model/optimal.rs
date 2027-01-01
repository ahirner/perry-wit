use crate::language::*;
use crate::physical::*;
use crate::histories::*;
use crate::simulation::System;
use crate::jobs::State;
use vstd::prelude::*;

verus! {

// The sum is only a termination measure. It assigns no frequency to an operation.
pub open spec fn measure(l: Seq<nat>) -> nat
    decreases l.len()
{
    if l.len() == 0 { 0 } else { l.last() + measure(l.drop_last()) }
}

pub open spec fn no_wider(a: Seq<nat>, b: Seq<nat>) -> bool {
    a.len() == b.len() && forall |i: int| 0 <= i < a.len() ==>
        #[trigger] a[i] <= #[trigger] b[i]
}

pub open spec fn improves(a: Seq<nat>, b: Seq<nat>) -> bool {
    no_wider(a, b) && exists |i: int| 0 <= i < a.len()
        && #[trigger] a[i] < #[trigger] b[i]
}

pub proof fn descends(a: Seq<nat>, b: Seq<nat>)
    requires no_wider(a, b)
    ensures measure(a) <= measure(b), improves(a, b) ==> measure(a) < measure(b)
    decreases a.len()
{
    if a.len() > 0 {
        let n = a.len() as int - 1;
        let x = a.drop_last();
        let y = b.drop_last();
        assert forall |i: int| 0 <= i < x.len() implies #[trigger] x[i]
            <= #[trigger] y[i] by { assert(a[i] <= b[i]); }
        descends(x, y);
        assert(a[n] <= b[n]);
        if improves(a, b) {
            let k = choose |i: int| 0 <= i < a.len()
                && #[trigger] a[i] < #[trigger] b[i];
            if k < n {
                assert(x[k] < y[k]);
                assert(improves(x, y));
            }
        }
    }
}

#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
pub struct Connector<C, T> {
    pub build: spec_fn(C) -> System<T>,
    pub dimensions: nat,
    pub ranks: spec_fn(C) -> Seq<nat>,
}

impl<C, T> Connector<C, T> {
    pub open spec fn target(self, p: Source, c: C) -> System<T> {
        System { header: p.header, ..(self.build)(c) }
    }

    pub open spec fn eligible(self, p: Source, c: C) -> bool {
        (self.ranks)(c).len() == self.dimensions && refines(p, self.target(p, c))
    }

    pub open spec fn minimal(self, p: Source, c: C) -> bool {
        self.eligible(p, c) && forall |other: C| #[trigger] self.eligible(p, other) ==>
            !improves((self.ranks)(other), (self.ranks)(c))
    }

    proof fn descend(self, p: Source, c: C)
        requires self.eligible(p, c)
        ensures exists |best: C| #[trigger] self.minimal(p, best)
        decreases measure((self.ranks)(c))
    {
        if self.minimal(p, c) {
            assert(exists |best: C| #[trigger] self.minimal(p, best));
        } else {
            let other = choose |other: C| #[trigger] self.eligible(p, other)
                && improves((self.ranks)(other), (self.ranks)(c));
            descends((self.ranks)(other), (self.ranks)(c));
            self.descend(p, other);
        }
    }

    pub open spec fn select(self, p: Source) -> C {
        choose |c: C| #[trigger] self.minimal(p, c)
    }

    pub proof fn module(self, p: Source, fallback: C)
        requires typed(p), self.eligible(p, fallback)
        ensures ({
            let c = self.select(p);
            let t = self.target(p, c);
            &&& self.minimal(p, c)
            &&& forall |xs: History| #[trigger] progress_at(t, xs)
            &&& forall |xs: History, a: FunctionId, b: FunctionId| #[trigger] compares(t, xs, a, b)
            &&& forall |xs: History| #[trigger] trace(t, xs) == trace(system(p.header, guest(p)), xs)
            &&& forall |other: C| #[trigger] improves((self.ranks)(other), (self.ranks)(c)) ==>
                exists |xs: History| !#[trigger] agrees_at(p, self.target(p, other), xs)
        })
    {
        self.descend(p, fallback);
        let c = self.select(p);
        let t = self.target(p, c);
        assert(self.minimal(p, c));
        assert forall |xs: History| #[trigger] progress_at(t, xs) by { target_progress(p, t, xs); }
        assert forall |xs: History, a: FunctionId, b: FunctionId| #[trigger] compares(t, xs, a, b) by {
            comparisons(p, t, xs, a, b);
        }
        assert forall |xs: History| #[trigger] trace(t, xs) == trace(system(p.header, guest(p)), xs) by {
            all_prefixes(p, t, xs);
        }
        assert forall |other: C| #[trigger] improves((self.ranks)(other), (self.ranks)(c)) implies
            exists |xs: History| !#[trigger] agrees_at(p, self.target(p, other), xs) by {
            assert(!self.eligible(p, other));
        }
    }
}

pub open spec fn ranks(l: Layout) -> Seq<nat> {
    Seq::new(l.len(), |i: int| l[i].rank())
}

pub open spec fn slots(p: Source) -> Connector<Layout, State> {
    Connector {
        build: |l: Layout| storage(p, l),
        dimensions: p.header.regions,
        ranks: |l: Layout| ranks(l),
    }
}

pub open spec fn layout(p: Source) -> Layout { slots(p).select(p) }

pub proof fn module(p: Source)
    requires typed(p)
    ensures
        well_formed(lower(p)), lower(p).header == p.header, lower(p).code.len() == p.code.len(),
        slots(p).minimal(p, layout(p)), layout(p).len() == p.header.regions,
        forall |xs: History| #[trigger] agrees(p, layout(p), xs),
        forall |xs: History| #[trigger] progress_at(storage(p, layout(p)), xs),
        forall |xs: History, k: int| #[trigger] retained(p.header, guest(p), xs, k),
        forall |xs: History| #[trigger] trace(storage(p, layout(p)), xs) == trace(system(p.header, guest(p)), xs),
        forall |xs: History, a: FunctionId, b: FunctionId|
            #[trigger] compares(storage(p, layout(p)), xs, a, b),
        forall |other: Layout| #[trigger] improves(ranks(other), ranks(layout(p))) ==>
            exists |xs: History| !#[trigger] agrees(p, other, xs)
{
    typed_lowering(p);
    inhabited(p);
    let fallback = general(p.header.regions);
    slots(p).module(p, fallback);
    assert forall |xs: History| #[trigger] agrees(p, layout(p), xs) by {
        assert(agrees_at(p, storage(p, layout(p)), xs));
    }
    assert forall |xs: History, k: int| #[trigger] retained(p.header, guest(p), xs, k) by {
        if 0 <= k <= xs.len() { source_growth(p, xs, k); }
    }
    assert forall |other: Layout| #[trigger] improves(ranks(other), ranks(layout(p))) implies
        exists |xs: History| !#[trigger] agrees(p, other, xs) by {
        assert(!slots(p).eligible(p, other));
        let xs = choose |xs: History| !#[trigger] agrees_at(p, storage(p, other), xs);
        assert(!agrees(p, other, xs));
    }
}

}
