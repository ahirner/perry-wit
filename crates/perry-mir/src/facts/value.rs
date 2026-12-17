use super::{Fact, Integer, Range, ResultDomain};
use crate::{Absence, join::Monotone};

/// Promise states possible now or after settlement. No bits means no producer reached the value.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Outcomes(u8);

impl Outcomes {
    pub(super) const PENDING: Self = Self(1);
    pub(super) const FULFILLED: Self = Self(2);
    pub(super) const REJECTED: Self = Self(4);
    pub(super) const ANY: Self = Self(7);

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.mask() == (self.mask() | other.mask())))]
    pub(super) fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) fn may_reject(self) -> bool {
        self.0 & Self::REJECTED.0 != 0
    }
}

/// Possible present, null and undefined states; the empty set is an unreachable value.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.tested(absence,true)))]
    pub(super) fn absent(absence: Absence) -> Self {
        Self {
            present: false,
            absent: Some(absence),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.tested(absence,truth)))]
    pub(super) fn test(absence: Absence, truth: bool) -> Self {
        if truth {
            Self::absent(absence)
        } else {
            Self {
                present: true,
                absent: Absence::Both.without(absence),
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.meet(self,other)))]
    pub(super) fn intersect(self, other: Self) -> Self {
        let absent = if self.absent.is_subset_of(other.absent) {
            self.absent
        } else if other.absent.is_subset_of(self.absent) {
            other.absent
        } else {
            None
        };
        Self {
            present: self.present && other.present,
            absent,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(!self.present && self.absent.is_none())))]
    pub(super) fn is_empty(self) -> bool {
        !self.present && self.absent.is_none()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.contains_any(absence)))]
    pub(crate) fn admits(self, absence: Absence) -> bool {
        !self.intersect(Self::absent(absence)).is_empty()
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Width {
    Fixed(Integer),
    Mixed,
}

impl Monotone for Width {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Fixed(a), Self::Fixed(b)) => match a.exact_common(b) {
                Some(integer) => Self::Fixed(integer),
                None => Self::Mixed,
            },
            _ => Self::Mixed,
        }
    }
}

/// Requirements join by width and observation strength. Retaining the source carrier is
/// terminal: later integer consumers convert at their uses instead of retyping the value.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Demand {
    #[default]
    None,
    Truncated(Width),
    Observed(Option<Width>),
    Original,
}

impl Demand {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.requested()))]
    pub(super) fn requirement(self) -> Option<Width> {
        match self {
            Self::Truncated(width) => Some(width),
            Self::Observed(width) => width,
            Self::None | Self::Original => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.registered(out)))]
    pub(super) fn register(self) -> Option<Integer> {
        self.width().map(Integer::register)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.projection(out)))]
    pub(super) fn width(self) -> Option<Integer> {
        match self {
            Self::Truncated(Width::Fixed(i)) | Self::Observed(Some(Width::Fixed(i))) => Some(i),
            Self::Truncated(Width::Mixed) => Some(Integer::U64),
            _ => None,
        }
    }
}

impl Monotone for Demand {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Original, _) | (_, Self::Original) => Self::Original,
            (Self::None, demand) | (demand, Self::None) => demand,
            (Self::Truncated(a), Self::Truncated(b)) => Self::Truncated(a.join(b)),
            _ => Self::Observed(self.requirement().join(other.requirement())),
        }
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.forward()))]
    pub(super) fn facts(&self) -> ValueFacts {
        self.facts
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.backward()))]
    pub(super) fn demand(&self) -> Demand {
        self.demand
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed =>
        ensures old(self).required(incoming, *final(self), changed),
    ))]
    pub(super) fn require(&mut self, incoming: Demand) -> bool {
        if !self.demand.advance(incoming) {
            return false;
        }
        if self.demand == Demand::Original {
            self.facts.domain = Fact::Original;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(report =>
        requires old(self).forward().range.legal(()),incoming.range.legal(()),
        ensures old(self).updated(incoming,specialize,*final(self),report),
    ))]
    pub(super) fn update(&mut self, incoming: ValueFacts, specialize: bool) -> (bool, bool) {
        let representation = Representation::value(
            specialize && self.demand != Demand::Original,
            self.demand.register(),
        );
        self.facts.join(incoming, representation)
    }
}

/// Numeric representation, interval, absence and promise settlement share the same edges.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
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

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Representation {
    Original(Option<Integer>),
    Specialized(Option<Integer>),
    Storage(Option<Integer>),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Representation {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out==if specialize {Self::Specialized(required)} else {Self::Original(required)},
    ))]
    pub(super) fn value(specialize: bool, required: Option<Integer>) -> Self {
        if specialize {
            Self::Specialized(required)
        } else {
            Self::Original(required)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.0==self.project(domain),
            out.1.is_some() && domain is Integer && !(self is Storage) ==> out.1==domain.fixed(),
    ))]
    fn resolve(self, domain: Fact) -> (Fact, Option<Integer>) {
        let domain = if matches!(self, Self::Original(_)) && domain == Fact::Numeric {
            Fact::Original
        } else {
            domain
        };
        let bounds = match (self, domain) {
            (Self::Storage(Some(width)), _) => Some(width),
            (Self::Original(width) | Self::Specialized(width), Fact::Literal) => width,
            _ => domain.integer(),
        };
        (domain, bounds)
    }
}

impl ValueFacts {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.comparable(other,optional,out)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.domain.combined(other.domain,self.range,other.range,out)))]
    pub(super) fn joined_domain(self, other: Self) -> Fact {
        self.domain.join(other.domain, self.range, other.range)
    }

    /// Returns whether facts changed and whether an interval widened. Storage joins widen
    /// immediately, while SSA values and return summaries allow one exact expansion first.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).range.legal(()), other.range.legal(()),
        ensures old(self).merged(other,representation,*final(self),out),
    ))]
    pub(super) fn join(&mut self, other: Self, representation: Representation) -> (bool, bool) {
        let common = self.joined_domain(other);
        let (domain, bounds) = representation.resolve(common);
        let mut hull = self.range;
        let expanded = hull.advance(other.range)
            && matches!(
                (self.range, other.range),
                (Range::Bounds(_), Range::Bounds(_))
            );
        let range = if expanded
            && (self.expanded || matches!(representation, Representation::Storage(_)))
        {
            self.range.widen(hull, bounds)
        } else {
            hull
        };
        let joined = Self {
            domain,
            range,
            presence: self.presence.join(other.presence),
            regex: self.regex.join(other.regex),
            outcome: self.outcome.join(other.outcome),
            expanded: self.expanded || expanded,
        };
        proof! {
            self.range.precision(range);
            other.range.precision(range);
            assert(self.domain.combined(other.domain,self.range,other.range,common));
        }
        let changed = *self != joined;
        *self = joined;
        (changed, range != hull)
    }
}

impl ResultDomain {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires value.range.legal(()),
        ensures self.returned(value,declared,external,out.0,out.1),
    ))]
    pub(super) fn return_value(
        self,
        mut value: ValueFacts,
        declared: Option<Integer>,
        external: bool,
    ) -> (ValueFacts, Demand) {
        let demand = match (self, declared) {
            (Self::Original, _) => {
                value.domain = Fact::Original;
                Demand::Observed(None)
            }
            (_, Some(width)) => {
                value.range = value.domain.cast_range(value.range, width);
                value.domain = Fact::Integer(width);
                Demand::Truncated(Width::Fixed(width))
            }
            (Self::Integer(width), None) => {
                if value.domain == Fact::Literal {
                    value.domain =
                        value
                            .domain
                            .join(Fact::Integer(width), value.range, Range::Bottom);
                }
                Demand::Truncated(Width::Fixed(width))
            }
            (Self::Inferred, None) if external => Demand::Observed(None),
            (Self::Inferred, None) => Demand::None,
        };
        (value, demand)
    }
}
