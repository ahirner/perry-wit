use super::{Integer, Interval};
use crate::join::Monotone;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Range {
    #[default]
    Bottom,
    Bounds(Interval),
    Unknown,
}

impl Range {
    pub(super) fn interval(self) -> Option<Interval> {
        match self {
            Self::Bounds(interval) => Some(interval),
            Self::Bottom | Self::Unknown => None,
        }
    }

    pub(super) fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, _) | (_, Self::Bottom) => Self::Bottom,
            (Self::Unknown, range) | (range, Self::Unknown) => range,
            (Self::Bounds(a), Self::Bounds(b)) => {
                let lower = a.lower.max(b.lower);
                let upper = a.upper.min(b.upper);
                if lower <= upper {
                    Self::Bounds(Interval { lower, upper })
                } else {
                    Self::Bottom
                }
            }
        }
    }

    fn include(self, domain: Integer) -> Option<Integer> {
        match self {
            Self::Bottom => Some(domain),
            Self::Bounds(interval) => interval.include(domain),
            Self::Unknown => None,
        }
    }

    fn within(self, limits: Interval) -> bool {
        match self {
            Self::Bottom => true,
            Self::Bounds(i) => i.within(limits),
            Self::Unknown => false,
        }
    }

    pub(super) fn fits(self, domain: Integer) -> bool {
        self.within(domain.limits())
    }

    pub(super) fn fits_exact_number(self) -> bool {
        self.within(Interval::CONSECUTIVE_DOUBLES)
    }

    /// The bounds of `domain`, or no bound without one.
    pub(super) fn of(domain: Option<Integer>) -> Self {
        domain.map_or(Self::Unknown, |domain| Self::Bounds(domain.limits()))
    }

    pub(super) fn converted(self, domain: Integer) -> Self {
        if self.fits(domain) {
            self
        } else {
            Self::Bounds(domain.limits())
        }
    }

    pub(super) fn clamp(interval: Interval, domain: Option<Integer>) -> Self {
        let range = Self::Bounds(interval);
        match domain {
            Some(width) => range.converted(width),
            None => range,
        }
    }

    /// Only moving endpoints advance to the next representation boundary.
    pub(super) fn widen(self, hull: Self, floor: Self) -> Self {
        let (Self::Bounds(old), Self::Bounds(mut next)) = (self, hull) else {
            return hull;
        };
        let required = hull.join(floor);
        let limits = match required {
            Self::Bounds(span) => span.envelope(),
            _ => Interval::FULL,
        };
        if next.lower < old.lower {
            next.lower = limits.lower;
        }
        if next.upper > old.upper {
            next.upper = limits.upper;
        }
        Self::Bounds(next)
    }
}

impl Monotone for Range {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Bounds(a), Self::Bounds(b)) => Self::Bounds(a.hull(b)),
            _ => Self::Unknown,
        }
    }
}

/// Literal integer values are eligible for specialization, but do not themselves impose
/// wrapping semantics on an unconstrained TypeScript computation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Fact {
    #[default]
    Bottom,
    Literal,
    Integer(Integer),
    Numeric,
    Original,
}

impl Fact {
    pub(super) fn cast_range(self, range: Range, domain: Integer) -> Range {
        match self {
            Self::Original | Self::Numeric => Range::Bounds(domain.limits()),
            _ => range.converted(domain),
        }
    }

    pub(super) fn join(self, other: Self, left: Range, right: Range) -> Self {
        let combined = match (self, other) {
            (Self::Bottom, fact) | (fact, Self::Bottom) => return fact,
            (Self::Numeric, _) | (_, Self::Numeric) => return Self::Numeric,
            (Self::Original, fact @ Self::Integer(_))
            | (fact @ Self::Integer(_), Self::Original) => {
                return if fact.needs_lossless_64() {
                    Self::Numeric
                } else {
                    Self::Original
                };
            }
            (Self::Original, _) | (_, Self::Original) => return Self::Original,
            (Self::Literal, Self::Literal) => return Self::Literal,
            (Self::Literal, Self::Integer(integer)) => left.include(integer),
            (Self::Integer(integer), Self::Literal) => right.include(integer),
            (Self::Integer(a), Self::Integer(b)) => a.exact_common(b),
        };
        match combined {
            Some(domain) => Self::Integer(domain),
            None => Self::Numeric,
        }
    }

    pub(super) fn integer(self) -> Option<Integer> {
        if let Self::Integer(integer) = self {
            Some(integer)
        } else {
            None
        }
    }

    pub(super) fn needs_numeric(self, preserves_integer: bool) -> bool {
        match self {
            Self::Integer(i) => {
                !preserves_integer && !Range::Bounds(i.limits()).fits_exact_number()
            }
            _ => self == Self::Numeric,
        }
    }

    pub(super) fn needs_lossless_64(self) -> bool {
        self.needs_numeric(false)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ResultDomain {
    Inferred,
    Integer(Integer),
    /// Escaping promises keep their declared payload representation, while their callees may
    /// still specialize arithmetic using known argument domains.
    Original,
}

impl From<Option<Integer>> for ResultDomain {
    fn from(integer: Option<Integer>) -> Self {
        integer.map_or(Self::Inferred, Self::Integer)
    }
}

/// Each context argument has exactly one representation constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ArgumentDomain {
    Original,
    Integer(Integer),
    Numeric,
}

impl ArgumentDomain {
    pub(super) fn integer(self) -> Option<Integer> {
        match self {
            Self::Integer(integer) => Some(integer),
            Self::Original | Self::Numeric => None,
        }
    }
}

impl From<Option<Integer>> for ArgumentDomain {
    fn from(integer: Option<Integer>) -> Self {
        integer.map_or(Self::Original, Self::Integer)
    }
}
