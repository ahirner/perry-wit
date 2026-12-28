use super::{Integer, Interval, demand::Demand};
use crate::types::Carrier;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Range {
    #[default]
    Bottom,
    Bounds(Interval),
    Unknown,
}

/// Literal integer values are eligible for specialization, but do not themselves impose
/// wrapping semantics on an unconstrained TypeScript computation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Fact {
    #[default]
    Bottom,
    Literal,
    Integer(Integer),
    Numeric,
    Original,
}

/// Promise states possible now or after settlement. No bits means no producer reached the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
}

/// Possible present, null and undefined states; the empty set is an unreachable value.
pub(crate) type Presence = Carrier<bool>;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct ValueState {
    pub(super) facts: ValueFacts,
    pub(super) demand: Demand,
}

impl ValueState {
    pub(super) fn new(facts: ValueFacts) -> Self {
        Self {
            facts,
            demand: Demand::None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns if self.demand is Original { ValueFacts{domain:Fact::Original,..self.facts} } else {self.facts}))]
    pub(super) fn facts(&self) -> ValueFacts {
        match self.demand {
            Demand::Original => ValueFacts {
                domain: Fact::Original,
                ..self.facts
            },
            _ => self.facts,
        }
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

impl ValueFacts {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self!=other))]
    pub(super) fn differs(self, other: Self) -> bool {
        self.domain != other.domain
            || self.range != other.range
            || self.outcome != other.outcome
            || self.presence.present != other.presence.present
            || self.presence.absent != other.presence.absent
            || self.regex != other.regex
            || self.expanded != other.expanded
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (Self{domain:Fact::Bottom,expanded:false,..self})))]
    pub(super) fn parameter(self) -> Self {
        Self {
            domain: Fact::Bottom,
            expanded: false,
            ..self
        }
    }
}
