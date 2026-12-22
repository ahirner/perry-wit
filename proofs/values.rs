use crate::absence::selected;
use crate::{numeric::endpoints, order::*, requirements::{Queue, Dependency}};
use std::hash::{BuildHasher, Hash};
use vstd::set_lib::lemma_len_subset;

verus! {
partial_order!(Range, open(crate) self <= r {
    self is Bottom || r is Unknown || ((self, r) matches (Self::Bounds(a), Self::Bounds(b)) && a.le(b))
});
partial_order!(Presence, open(crate) self <= b { (self.present ==> b.present) && self.absent.le(b.absent) });
broadcast use crate::bitmap::bit_union;

impl Outcomes {
    pub(super) closed spec fn permits(self, flag: u8) -> bool { self.0 & flag != 0 }
    pub(super) closed spec fn combined(self, rhs: Self, out: Self) -> bool {
        forall |flag| #[trigger] out.permits(flag) == (self.permits(flag) || rhs.permits(flag))
    }
}
impl Fact {
    pub(super) open spec fn wide(self) -> bool {
        self is Numeric || (self matches Fact::Integer(i) && i.domain().0 == 64)
    }
}
impl ValueState {
    pub(super) closed spec fn updated(self, z: Self, i: ValueFacts, out: (bool, bool)) -> bool {
        self.demand() == z.demand() && self.facts.grew(i, false, z.facts, (self.facts != z.facts, out.1))
            && self.facts().grew(i, false, z.facts(), out)
    }
    proof fn forward_progress<O: Copy + Eq + Hash, S: BuildHasher + Default>(
        self, z: Self, i: ValueFacts, out: (bool, bool), edge: Dependency, c: usize,
        start: (usize, usize), specialize: bool, select: bool, q: Queue<O, S>, t: Queue<O, S>,
    )
        requires self.updated(z, i, out), q.routed(t, c, edge, start, (self, z), specialize, select),
        ensures ({
            let a = self.facts(); let b = z.facts();
            let other = a.range == b.range && (a.domain != b.domain || a.argument() != b.argument());
            &&& out.0 as nat + a.range_rank() <= b.range_rank() + other as nat
            &&& crate::work() ==> forall |j| #[trigger] t.used(Some(j)) <= q.used(Some(j)) + out.0 as nat
        }),
    { self.facts().convergence(i, false, z.facts(), out); }
    pub(super) closed spec fn required(self, z: Self, d: Demand, changed: bool) -> bool {
        self.facts == z.facts && advanced(self.demand(), d, z.demand(), changed)
            && z.facts() == if z.demand() is Original { ValueFacts { domain: Fact::Original, ..self.facts() } } else { self.facts() }
    }
}
impl ValueFacts {
    pub(super) open spec fn argument(self) -> Self { Self { domain: Fact::Bottom, expanded: false, ..self } }
    spec fn reached(self) -> Set<i128> {
        match self.range {
            Range::Bottom => Set::empty(), Range::Unknown => endpoints(),
            Range::Bounds(i) => endpoints().filter(|x: i128| if x <= 0 { i.lower <= x } else { x <= i.upper }),
        }
    }
    spec fn range_rank(self) -> nat {
        let phase = match self.range { Range::Bottom => 0, Range::Bounds(_) => 1 + self.expanded as nat, Range::Unknown => 3 };
        phase + self.reached().len()
    }
    proof fn convergence(self, input: Self, storage: bool, z: Self, out: (bool, bool))
        requires self.grew(input, storage, z, out),
        ensures self.reached().subset_of(z.reached()),
            self.reached().len() + out.1 as nat <= z.reached().len() <= endpoints().len(),
            self.range_rank() + (self.range != z.range) as nat <= z.range_rank() <= 3 + endpoints().len(),
    {
        lemma_len_subset(self.reached(), z.reached()); lemma_len_subset(z.reached(), endpoints());
        if let (Range::Bounds(a), Range::Bounds(b)) = (self.range, z.range) {
            if out.1 || self.expanded && a != b {
                self.reached().lemma_subset_not_in_lt(z.reached(), if a.lower != b.lower { b.lower } else { b.upper });
            }
        }
    }
    pub(super) open spec fn fits(self, i: Integer) -> bool {
        self.domain is Bottom || (self.domain is Literal && self.range.le(Range::Bounds(i.range())))
            || (self.domain matches Fact::Integer(d) && d.range().le(i.range()))
    }
    pub(super) open spec fn carrier(self, other: Self, chosen: Fact, storage: bool) -> bool {
        &&& chosen matches Fact::Integer(i) ==> self.fits(i) && other.fits(i)
        &&& self.domain is Integer || other.domain is Integer ==> forall |i: Integer|
            #[trigger] self.fits(i) && other.fits(i) ==> {
                ||| chosen matches Fact::Integer(j) && j.height() <= i.height()
                ||| storage && chosen is Original && i.domain().0 == 64
            }
    }

    pub(super) open spec fn grew(self, input: Self, storage: bool, result: Self, out: (bool, bool)) -> bool {
        &&& out.0 == (self != result)
        &&& least(self.presence, input.presence, result.presence)
        &&& least(self.regex, input.regex, result.regex)
        &&& self.outcome.combined(input.outcome, result.outcome)
        &&& self.carrier(input, result.domain, storage)
        &&& storage ==> result.domain.wide() == (self.domain.wide() || input.domain.wide())
        &&& self.range.le(result.range) && input.range.le(result.range)
        &&& forall |i: Integer| #[trigger] result.range.le(Range::Bounds(i.range())) ==
            (self.range.le(Range::Bounds(i.range())) && input.range.le(Range::Bounds(i.range())))
        &&& exists |h| #[trigger] least(self.range, input.range, h) && {
            let grows = self.range is Bounds && h is Bounds && h != self.range;
            &&& out.1 == (result.range != h)
            &&& result.expanded == (self.expanded || grows)
            &&& if !grows || !(self.expanded || storage) { result.range == h } else {
                (self.range, h, result.range) matches (Range::Bounds(old), Range::Bounds(span), Range::Bounds(r))
                    && exists |limits| #[trigger] span.maximal(limits)
                        && r.lower == if span.lower == old.lower { old.lower } else { limits.lower }
                        && r.upper == if span.upper == old.upper { old.upper } else { limits.upper }
            }
        }
    }
}
}
