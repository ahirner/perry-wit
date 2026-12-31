use super::{Demand, Fact, Feedback, Integer, Range, Repr};
use crate::{
    Absence,
    join::Monotone,
    optional::Carrier,
    types::{NeverType, OptionalType, PromiseType},
};
use pliron::{context::Context, r#type::TypeHandle};

/// Promise states possible now or after settlement. No bits means no producer reached the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Outcomes(u8);

impl Outcomes {
    pub(super) const PENDING: Self = Self(1);
    pub(super) const FULFILLED: Self = Self(2);
    pub(super) const REJECTED: Self = Self(4);
    pub(super) const ANY: Self = Self(7);

    pub(super) fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) fn may_reject(self) -> bool {
        self.0 & Self::REJECTED.0 != 0
    }

    pub(super) fn unknown(ctx: &Context, mut ty: TypeHandle) -> Self {
        loop {
            let view = ty.deref(ctx);
            if view.is::<PromiseType>() {
                return Self::ANY;
            }
            let Some(optional) = view.downcast_ref::<OptionalType>() else {
                return Self::default();
            };
            ty = optional.value();
        }
    }
}

/// Possible present, null and undefined states; the empty set is an unreachable value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Presence {
    pub(super) present: bool,
    pub(super) absent: Option<Absence>,
}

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

    pub(super) fn declared(ctx: &Context, ty: TypeHandle) -> Self {
        let view = ty.deref(ctx);
        if !view.is::<OptionalType>() {
            return Self {
                present: !view.is::<NeverType>(),
                absent: None,
            };
        }
        drop(view);
        let carrier = Carrier::of(ctx, ty);
        Self {
            present: !carrier.present.deref(ctx).is::<NeverType>(),
            absent: carrier.absent,
        }
    }

    pub(super) fn absent(absence: Absence) -> Self {
        Self {
            present: false,
            absent: Some(absence),
        }
    }

    pub(super) fn without(self, absence: Absence) -> Self {
        Self {
            absent: self.absent.and_then(|held| held.refine(absence, false)),
            ..self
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
        !self.intersect(Self::absent(absence)).is_empty()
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

    pub(super) fn facts(&self) -> ValueFacts {
        match self.demand {
            Demand::Original => ValueFacts {
                domain: Fact::Original,
                ..self.facts
            },
            _ => self.facts,
        }
    }

    pub(super) fn demand(&self) -> Demand {
        self.demand
    }

    pub(super) fn require(&mut self, d: Demand) -> bool {
        self.demand.advance(d)
    }

    pub(super) fn update(
        &mut self,
        input: ValueFacts,
        representation: Representation,
    ) -> (bool, bool) {
        let before = self.facts();
        let (_, widened) = self.facts.merge(input, self.demand, representation);
        (before != self.facts(), widened)
    }
}

/// Numeric representation, interval, absence and promise settlement share the same edges.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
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
    Computed,
    Merged,
    Stored,
}

impl ValueFacts {
    pub(super) fn comparison(self, other: Self, optional: bool) -> Option<Integer> {
        if optional || self.domain == Fact::Bottom || other.domain == Fact::Bottom {
            return None;
        }
        self.joined_domain(other).integer()
    }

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

    pub(super) fn joined_domain(self, other: Self) -> Fact {
        self.domain.joined(self.range, (other.domain, other.range))
    }

    /// A value whose uses read only its low bits takes their register. A load or an unconverted
    /// edge still yields the number itself.
    fn held_by(self, demand: Demand) -> Self {
        let (domain, range) = self.domain.held_by(self.range, demand);
        Self {
            domain,
            range,
            ..self
        }
    }

    pub(super) fn merge(
        &mut self,
        other: Self,
        demand: Demand,
        representation: Representation,
    ) -> (bool, bool) {
        let before = *self;
        *self = self.held_by(demand);
        let (_, widened) = self.join(other.held_by(demand), representation);
        (before != *self, widened)
    }

    /// Returns whether facts changed and whether an interval widened.
    pub(super) fn join(&mut self, other: Self, representation: Representation) -> (bool, bool) {
        let common = self.joined_domain(other);
        let (domain, feedback) = match (representation, common) {
            (Representation::Computed, _) => (common, Feedback::Impossible),
            (Representation::Merged, _) if !self.expanded => (common, Feedback::Impossible),
            (Representation::Stored, Fact::Integer(integer)) if !Repr::F64.holds(integer) => {
                (Fact::Original, Feedback::Possible)
            }
            _ => (common, Feedback::Possible),
        };
        let before = *self;
        self.domain = domain;
        self.presence = self.presence.join(other.presence);
        self.regex = self.regex.join(other.regex);
        self.outcome = self.outcome.join(other.outcome);

        let hull = self.range.join(other.range);
        self.expanded |=
            matches!((self.range, hull), (Range::Bounds(old), Range::Bounds(next)) if old != next);
        self.range = self.range.widen(other.range, feedback);
        (*self != before, self.range != hull)
    }
}
