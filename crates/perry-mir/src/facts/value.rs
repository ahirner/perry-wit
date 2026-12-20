use super::{Demand, Fact, Integer, Range};
use crate::{Absence, join::Monotone};

/// Promise states possible now or after settlement. No bits means no producer reached the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Outcomes(u8);

impl Outcomes {
    pub(super) const PENDING: Self = Self(1);
    pub(super) const FULFILLED: Self = Self(2);
    pub(super) const REJECTED: Self = Self(4);
    pub(super) const ANY: Self = Self(7);

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.combined(other, out)))]
    pub(super) fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) fn may_reject(self) -> bool {
        self.0 & Self::REJECTED.0 != 0
    }
}

/// Possible present, null and undefined states; the empty set is an unreachable value.
pub(crate) type Presence = crate::optional::Carrier<bool>;

impl Monotone for Presence {
    fn join(self, other: Self) -> Self {
        Self {
            present: self.present || other.present,
            absent: self.absent.join(other.absent),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Presence {
    pub(super) const PRESENT: Self = Self {
        present: true,
        absent: None,
    };
    pub(super) const ANY: Self = Self {
        present: true,
        absent: Some(Absence::Both),
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.present == !truth, selected(Absence::Both, absence, truth, out.absent)))]
    pub(super) fn test(absence: Absence, truth: bool) -> Self {
        Self {
            present: !truth,
            absent: Absence::Both.refine(absence, truth),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures forall |p: Self| #[trigger] p.le(out) == (p.le(self) && p.le(other))))]
    pub(super) fn intersect(self, other: Self) -> Self {
        Self {
            present: self.present && other.present,
            absent: match (self.absent, other.absent) {
                (Some(a), Some(b)) => a.refine(b, true),
                _ => None,
            },
        }
    }

    pub(super) fn is_empty(self) -> bool {
        !self.present && self.absent.is_none()
    }

    pub(crate) fn admits(self, absence: Absence) -> bool {
        !self.intersect(Self::test(absence, true)).is_empty()
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct ValueState {
    facts: ValueFacts,
    demand: Demand,
}

impl ValueState {
    pub(super) fn new(facts: ValueFacts) -> Self {
        Self {
            facts,
            demand: Demand::None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.facts()))]
    pub(super) fn facts(&self) -> ValueFacts {
        match self.demand {
            Demand::Original => ValueFacts {
                domain: Fact::Original,
                ..self.facts
            },
            _ => self.facts,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.demand()))]
    pub(super) fn demand(&self) -> Demand {
        self.demand
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures old(self).required(*final(self), d, out)))]
    pub(super) fn require(&mut self, d: Demand) -> bool {
        self.demand.advance(d)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures old(self).updated(*final(self), input, out)))]
    pub(super) fn update(&mut self, input: ValueFacts, specialize: bool) -> (bool, bool) {
        let before = self.facts();
        let (_, widened) = self.facts.join(input, Representation::Value { specialize });
        (before != self.facts(), widened)
    }
}

/// Numeric representation, interval, absence and promise settlement share the same edges.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct ValueFacts {
    pub(super) domain: Fact,
    pub(super) range: Range,
    pub(super) outcome: Outcomes,
    pub(super) presence: Presence,
    /// Absence contributes no pattern. An unknown present pattern can lose both refinements.
    pub(super) regex: Option<crate::RegexShape>,
    pub(super) expanded: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Representation {
    Value { specialize: bool },
    Storage,
}

impl ValueFacts {
    pub(super) fn comparison(self, other: Self, optional: bool) -> Option<Integer> {
        if optional || self.domain == Fact::Bottom || other.domain == Fact::Bottom {
            return None;
        }
        self.joined_domain(other).integer()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.argument()))]
    pub(super) fn parameter(self) -> Self {
        Self {
            domain: Fact::Bottom,
            expanded: false,
            ..self
        }
    }

    pub(super) fn numeric(domain: Fact, range: Range) -> Self {
        Self {
            domain,
            range,
            ..Self::default()
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.carrier(other, out, false),
        self.domain.wide() || other.domain.wide() ==> out.wide()))]
    pub(super) fn joined_domain(self, other: Self) -> Fact {
        let (integer, extra) = match (self.domain, other.domain) {
            (Fact::Bottom, fact) | (fact, Fact::Bottom) => return fact,
            (Fact::Numeric, _) | (_, Fact::Numeric) => return Fact::Numeric,
            (Fact::Original, fact) | (fact, Fact::Original) => {
                return if fact.needs_lossless_64() {
                    Fact::Numeric
                } else {
                    Fact::Original
                };
            }
            (Fact::Literal, Fact::Literal) => return Fact::Literal,
            (Fact::Literal, Fact::Integer(i)) => (i, self.range),
            (Fact::Integer(i), Fact::Literal) => (i, other.range),
            (Fact::Integer(a), Fact::Integer(b)) => (a, Range::Bounds(b.limits())),
        };
        match extra {
            Range::Bottom => Fact::Integer(integer),
            Range::Unknown => Fact::Numeric,
            Range::Bounds(interval) => match interval.include(integer) {
                Some(domain) => Fact::Integer(domain),
                None => Fact::Numeric,
            },
        }
    }

    /// Returns whether facts changed and whether an interval widened. Storage joins widen
    /// immediately, while SSA values and return summaries allow one exact expansion first.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        old(self).grew(other, representation is Storage, *final(self), out)))]
    pub(super) fn join(&mut self, other: Self, representation: Representation) -> (bool, bool) {
        let common = self.joined_domain(other);
        let (use_original, widen) = match representation {
            Representation::Value { specialize } => {
                (!specialize && common == Fact::Numeric, self.expanded)
            }
            // A common integer can be wider than every input (e.g. I32 and U32).
            Representation::Storage => (
                common.needs_lossless_64()
                    && !self.domain.needs_lossless_64()
                    && !other.domain.needs_lossless_64(),
                true,
            ),
        };
        let before = *self;
        self.domain = if use_original { Fact::Original } else { common };
        self.presence = self.presence.join(other.presence);
        self.regex = self.regex.join(other.regex);
        self.outcome = self.outcome.join(other.outcome);

        let hull = self.range.join(other.range);
        self.range = match (self.range, hull) {
            (Range::Bounds(old), Range::Bounds(mut next)) if old != next => {
                if widen {
                    let (_, limits) = next.coverage();
                    if next.lower < old.lower {
                        next.lower = limits.lower;
                    }
                    if next.upper > old.upper {
                        next.upper = limits.upper;
                    }
                }
                self.expanded = true;
                Range::Bounds(next)
            }
            _ => hull,
        };
        (*self != before, self.range != hull)
    }
}
