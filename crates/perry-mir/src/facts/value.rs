use super::{
    Integer,
    state::{Fact, Presence, Range, ValueFacts, ValueState},
};
use crate::{Absence, join::Monotone};

impl Monotone for Presence {
    fn join(self, other: Self) -> Self {
        Self {
            present: self.present || other.present,
            absent: self.absent.join(other.absent),
        }
    }
}

impl Presence {
    pub(super) const PRESENT: Self = Self {
        present: true,
        absent: None,
    };
    pub(super) const ANY: Self = Self {
        present: true,
        absent: Some(Absence::Both),
    };

    pub(super) fn test(absence: Absence, truth: bool) -> Self {
        Self {
            present: !truth,
            absent: Absence::Both.refine(absence, truth),
        }
    }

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

impl ValueState {
    pub(super) fn update(&mut self, input: ValueFacts, specialize: bool) -> (bool, bool) {
        let before = self.facts();
        let (_, widened) = self.facts.join(input, Representation::Value { specialize });
        (before.differs(self.facts()), widened)
    }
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

    pub(super) fn numeric(domain: Fact, range: Range) -> Self {
        Self {
            domain,
            range,
            ..Self::default()
        }
    }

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
        (self.differs(before), self.range != hull)
    }
}
