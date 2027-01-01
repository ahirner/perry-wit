use crate::language::*;
use crate::physical::*;
use crate::histories::*;
use vstd::prelude::*;

verus! {

// The sum is only a termination measure. It assigns no frequency to an operation.
pub open spec fn measure(l: Layout) -> nat
    decreases l.len()
{
    if l.len() == 0 { 0 } else { l.last().rank() + measure(l.drop_last()) }
}

pub open spec fn no_wider(a: Layout, b: Layout) -> bool {
    a.len() == b.len() && forall |i: int| 0 <= i < a.len() ==>
        #[trigger] a[i].rank() <= #[trigger] b[i].rank()
}

pub open spec fn improves(a: Layout, b: Layout) -> bool {
    no_wider(a, b) && exists |i: int| 0 <= i < a.len()
        && #[trigger] a[i].rank() < #[trigger] b[i].rank()
}

pub proof fn descends(a: Layout, b: Layout)
    requires no_wider(a, b)
    ensures measure(a) <= measure(b), improves(a, b) ==> measure(a) < measure(b)
    decreases a.len()
{
    if a.len() > 0 {
        let n = a.len() as int - 1;
        let x = a.drop_last();
        let y = b.drop_last();
        assert forall |i: int| 0 <= i < x.len() implies #[trigger] x[i].rank()
            <= #[trigger] y[i].rank() by { assert(a[i].rank() <= b[i].rank()); }
        descends(x, y);
        assert(a[n].rank() <= b[n].rank());
        if improves(a, b) {
            let k = choose |i: int| 0 <= i < a.len()
                && #[trigger] a[i].rank() < #[trigger] b[i].rank();
            if k < n {
                assert(x[k].rank() < y[k].rank());
                assert(improves(x, y));
            }
        }
    }
}

pub open spec fn minimal(p: Source, l: Layout) -> bool {
    eligible(p, l) && forall |other: Layout| #[trigger] eligible(p, other) ==> !improves(other, l)
}

proof fn descend(p: Source, candidate: Layout)
    requires eligible(p, candidate)
    ensures exists |l: Layout| #[trigger] minimal(p, l)
    decreases measure(candidate)
{
    if minimal(p, candidate) {
        assert(exists |l: Layout| #[trigger] minimal(p, l));
    } else {
        let other = choose |other: Layout| #[trigger] eligible(p, other) && improves(other, candidate);
        descends(other, candidate);
        descend(p, other);
    }
}

pub open spec fn layout(p: Source) -> Layout {
    choose |l: Layout| #[trigger] minimal(p, l)
}

pub open spec fn loses_at(p: Source, other: Layout, xs: History) -> bool {
    !agrees(p, other, xs)
}

pub proof fn cheaper_counterexample(p: Source, l: Layout, other: Layout)
    requires minimal(p, l), improves(other, l)
    ensures exists |xs: History| #[trigger] loses_at(p, other, xs)
{
    assert(!eligible(p, other));
    let xs = choose |xs: History| !#[trigger] agrees(p, other, xs);
    assert(loses_at(p, other, xs));
}

pub proof fn module(p: Source)
    requires typed(p)
    ensures
        well_formed(lower(p)),
        minimal(p, layout(p)),
        lower(p).header == p.header,
        lower(p).code.len() == p.code.len(),
        layout(p).len() == p.header.regions,
        forall |xs: History| #[trigger] agrees(p, layout(p), xs),
        forall |xs: History, k: int| #[trigger] retained(p.header, guest(p), xs, k),
        forall |xs: History, k: int| #[trigger] retained(p.header, compiled(lower(p), layout(p)), xs, k),
        forall |xs: History| #[trigger] trace(p.header, compiled(lower(p), layout(p)), xs)
            == trace(p.header, guest(p), xs),
        forall |xs: History, a: FunctionId, b: FunctionId|
            #[trigger] compares(p.header, compiled(lower(p), layout(p)), xs, a, b)
            && compares(p.header, guest(p), xs, a, b),
        forall |other: Layout| #[trigger] improves(other, layout(p)) ==>
            exists |xs: History| #[trigger] loses_at(p, other, xs)
{
    typed_lowering(p);
    inhabited(p);
    descend(p, general(p.header.regions));
    assert(minimal(p, layout(p)));
    assert forall |xs: History, k: int| #[trigger] retained(p.header, guest(p), xs, k) by {
        frame_preservation(p, layout(p), xs, k);
    }
    assert forall |xs: History, k: int| #[trigger] retained(p.header, compiled(lower(p), layout(p)), xs, k) by {
        frame_preservation(p, layout(p), xs, k);
    }
    assert forall |xs: History| #[trigger] trace(p.header, compiled(lower(p), layout(p)), xs)
        == trace(p.header, guest(p), xs) by {
        all_prefixes(p, layout(p), xs);
    }
    assert forall |xs: History, a: FunctionId, b: FunctionId|
        #[trigger] compares(p.header, compiled(lower(p), layout(p)), xs, a, b)
        && compares(p.header, guest(p), xs, a, b) by {
        comparisons(p, layout(p), xs, a, b);
    }
    assert forall |other: Layout| #[trigger] improves(other, layout(p)) implies
        exists |xs: History| #[trigger] loses_at(p, other, xs) by {
        cheaper_counterexample(p, layout(p), other);
    }
}

// Comparing layouts one region at a time gives the ordinary scalar minimum
// whenever the alternatives leave all other costs unchanged.
pub proof fn region_minimum(p: Source, other: Layout, r: int)
    requires
        typed(p),
        eligible(p, other),
        0 <= r < p.header.regions,
        forall |i: int| 0 <= i < other.len() && i != r ==>
            #[trigger] other[i].rank() == layout(p)[i].rank()
    ensures layout(p)[r].rank() <= other[r].rank()
{
    module(p);
    let l = layout(p);
    if other[r].rank() < l[r].rank() {
        assert forall |i: int| 0 <= i < other.len() implies #[trigger] other[i].rank()
            <= #[trigger] l[i].rank() by {
            if i != r { assert(other[i].rank() == l[i].rank()); }
        }
        assert(improves(other, l));
    }
}

}
