use super::{Integer, Interval};
use crate::join::Monotone;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(Structural))]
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

    pub(super) fn of(domain: Option<Integer>) -> Self {
        Self::Unknown.clamp(domain)
    }

    pub(super) fn clamp(self, domain: Option<Integer>) -> Self {
        match domain {
            Some(width) if !self.fits(width) => Self::Bounds(width.limits()),
            _ => self,
        }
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
            _ => range.clamp(Some(domain)),
        }
    }

    pub(super) fn integer(self) -> Option<Integer> {
        if let Self::Integer(integer) = self {
            Some(integer)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self is Numeric || (!preserves_integer && self.wide())))]
    pub(super) fn needs_numeric(self, preserves_integer: bool) -> bool {
        match self {
            Self::Integer(i) => {
                !preserves_integer && !i.limits().within(Interval::CONSECUTIVE_DOUBLES)
            }
            _ => self == Self::Numeric,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.wide()))]
    pub(super) fn needs_lossless_64(self) -> bool {
        self.needs_numeric(false)
    }
}
