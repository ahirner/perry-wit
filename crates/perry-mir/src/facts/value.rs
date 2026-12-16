use super::{Fact, Integer, Outcomes, Range};
use crate::Absence;
use pliron::{context::Context, r#type::TypeHandle};

/// Possible present, null and undefined states; the empty set is an unreachable value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Presence(u8);

impl Presence {
    pub(super) const PRESENT: Self = Self(1);
    pub(super) const ANY: Self = Self(7);

    pub(super) fn absent(absence: Absence) -> Self {
        Self(match absence {
            Absence::Null => 2,
            Absence::Undefined => 4,
            Absence::Both => 6,
        })
    }

    pub(super) fn declared(ctx: &Context, ty: TypeHandle) -> Self {
        let absent = crate::absence(ctx, ty).map_or(Self::default(), Self::absent);
        if crate::present_type(ctx, ty)
            .deref(ctx)
            .is::<crate::NeverType>()
        {
            absent
        } else {
            Self::PRESENT.join(absent)
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    pub(super) fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
    pub(super) fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
    pub(super) fn is_empty(self) -> bool {
        self.0 == 0
    }
    pub(crate) fn admits(self, absence: Absence) -> bool {
        self.0 & Self::absent(absence).0 != 0
    }
}

/// Requirements join by width and observation strength. Retaining the source carrier is
/// terminal: later integer consumers convert at their uses instead of retyping the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Demand {
    #[default]
    None,
    Truncated(Option<Integer>),
    Observed(Option<Integer>),
    Original,
}

impl Demand {
    pub(super) fn width(self) -> Option<Integer> {
        match self {
            Self::Truncated(integer) | Self::Observed(integer) => integer,
            Self::None | Self::Original => None,
        }
    }

    fn join(self, other: Self) -> Self {
        let width = match (self.width(), other.width()) {
            (Some(a), Some(b)) => Some(a.common(b)),
            (a, b) => a.or(b),
        };
        match (self, other) {
            (Self::Original, _) | (_, Self::Original) => Self::Original,
            (Self::Observed(_), _) | (_, Self::Observed(_)) => Self::Observed(width),
            (Self::Truncated(_), _) | (_, Self::Truncated(_)) => Self::Truncated(width),
            (Self::None, Self::None) => Self::None,
        }
    }
}

#[derive(Clone, Copy, Default)]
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
        self.facts
    }

    pub(super) fn demand(&self) -> Demand {
        self.demand
    }

    pub(super) fn require(&mut self, incoming: Demand) -> bool {
        let demand = self.demand.join(incoming);
        if demand == self.demand {
            return false;
        }
        self.demand = demand;
        if demand == Demand::Original {
            self.facts.domain = Fact::Original;
        }
        true
    }

    pub(super) fn update(&mut self, incoming: ValueFacts, specialize: bool) -> (bool, bool) {
        let representation = Representation::value(
            specialize && self.demand != Demand::Original,
            self.demand.width().map(Integer::register),
        );
        self.facts.join(incoming, representation)
    }
}

/// Layout of present regex values. Null and undefined contribute no layout.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum RegexOrigin {
    #[default]
    Bottom,
    Pattern(crate::RegexShape),
    MatchArray,
    Other,
}

impl RegexOrigin {
    fn join(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Pattern(a), Self::Pattern(b)) => Self::Pattern(a.join(b)),
            (a, b) if a == b => a,
            _ => Self::Other,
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
    pub(super) regex: RegexOrigin,
    expanded: bool,
    /// An integer literal outside the demanded width reached this value on an exact (not
    /// widening) join, so narrowing it would change the value rather than wrap an overflow.
    pub(super) inexact: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Representation {
    Original(Option<Integer>),
    Specialized(Option<Integer>),
    Storage(Option<Integer>),
}

impl Representation {
    pub(super) fn value(specialize: bool, required: Option<Integer>) -> Self {
        if specialize {
            Self::Specialized(required)
        } else {
            Self::Original(required)
        }
    }

    fn resolve(self, domain: Fact) -> (Fact, Option<Integer>) {
        let domain = if matches!(self, Self::Original(_)) && domain == Fact::Numeric {
            Fact::Original
        } else {
            domain
        };
        let bounds = match self {
            Self::Storage(declared) => declared.or(domain.integer()),
            Self::Original(required) | Self::Specialized(required) => match domain {
                Fact::Literal { .. } => required,
                _ => domain.integer(),
            },
        };
        (domain, bounds)
    }
}

impl ValueFacts {
    pub(super) fn numeric(domain: Fact, range: Range) -> Self {
        Self {
            domain,
            range,
            ..Self::default()
        }
    }

    /// Returns whether facts changed and whether an interval widened. Storage joins widen
    /// immediately, while SSA values and return summaries allow one exact expansion first.
    pub(super) fn join(&mut self, other: Self, representation: Representation) -> (bool, bool) {
        let (domain, bounds) = representation.resolve(self.domain.join(other.domain));
        let step = self.range.join_step(
            other.range,
            bounds,
            self.expanded || matches!(representation, Representation::Storage(_)),
        );
        let joined = Self {
            domain,
            range: step.range,
            presence: self.presence.join(other.presence),
            regex: self.regex.join(other.regex),
            outcome: self.outcome.join(other.outcome),
            expanded: self.expanded || step.expanded,
            inexact: self.inexact
                || other.inexact
                || (step.clamped && matches!(domain, Fact::Literal { .. })),
        };
        let changed = *self != joined;
        *self = joined;
        (changed, step.widened)
    }
}
