use crate::order::*;
structural_equality!(Presence, ValueFacts, Outcomes, Fact);
verus! {
impl Order for Presence {
    open(crate) spec fn le(self, b: Self) -> bool {
        (self.present ==> b.present) && self.absent.le(b.absent)
    }
    open(crate) spec fn level(self) -> nat { self.present as nat + self.absent.level() }
    proof fn ordered(self, b: Self, c: Self) { self.absent.ordered(b.absent, c.absent); }
}
impl ValueState {
    pub(super) closed spec fn updated(self, z: Self, i: ValueFacts, out: (bool, bool)) -> bool {
        &&& self.demand() == z.demand()
        &&& self.facts.grew(i, false, z.facts, (self.facts != z.facts, out.1))
        &&& self.facts().grew(i, false, z.facts(), out)
    }
    pub(super) closed spec fn required(self, z: Self, d: Demand, changed: bool) -> bool {
        &&& self.facts == z.facts && advanced(self.demand(), d, z.demand(), changed)
        &&& z.facts() == if z.demand() is Original {
            ValueFacts { domain: Fact::Original, ..self.facts() }
        } else { self.facts() }
    }
}
impl ValueFacts {
    pub(super) open spec fn fits(self, i: Integer) -> bool {
        match self.domain {
            Fact::Bottom => true,
            Fact::Literal => self.range.le(Range::Bounds(i.range())),
            Fact::Integer(d) => d.range().inside(i.range()),
            _ => false,
        }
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
        &&& self.carrier(input, result.domain, storage)
        &&& storage ==> result.domain.wide() == (self.domain.wide() || input.domain.wide())
        &&& self.range.le(result.range) && input.range.le(result.range)
        &&& forall |i: Integer| #[trigger] self.range.le(Range::Bounds(i.range()))
            && input.range.le(Range::Bounds(i.range())) ==> result.range.le(Range::Bounds(i.range()))
        &&& exists |h| #[trigger] least(self.range, input.range, h) && {
            let grows = self.range is Bounds && h is Bounds && h != self.range;
            &&& result.expanded == (self.expanded || grows)
            &&& out.1 == (result.range != h)
            &&& if !grows || !(self.expanded || storage) { result.range == h } else {
                (self.range, h, result.range) matches (Range::Bounds(old), Range::Bounds(span), Range::Bounds(r))
                    && span.preserves(r)
                    && forall |x: crate::Interval| #[trigger] span.preserves(x) ==> {
                        &&& if span.lower == old.lower { r.lower == old.lower } else { r.lower <= x.lower }
                        &&& if span.upper == old.upper { r.upper == old.upper } else { x.upper <= r.upper }
                    }
            }
        }
    }
}
}
