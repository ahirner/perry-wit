use super::{Demand, Integer, Range};
#[cfg(verus_keep_ghost)]
use super::{law::Order as _, numeric::Interval};
use crate::join::Monotone;

/// Literal integer values are eligible for specialization, but do not themselves impose
/// wrapping semantics on an unconstrained TypeScript computation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Fact {
    #[default]
    Bottom,
    Literal,
    Integer(Integer),
    Original,
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self is Original ==> out == Range::Bounds(domain.limits()), out.le(Range::Bounds(domain.limits())), forall |v: int| range.values()(v) ==> out.values()(#[trigger] domain.wrapped(v))))]
    pub(super) fn cast_range(self, range: Range, domain: Integer) -> Range {
        match self {
            Self::Original => Range::Bounds(domain.limits()),
            _ => range.clamp(Some(domain)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self { Self::Integer(i) => Some(i), _ => None }))]
    pub(super) fn integer(self) -> Option<Integer> {
        if let Self::Integer(integer) = self {
            Some(integer)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.keeps(range, out), other.0.keeps(other.1, out)))]
    pub(super) fn joined(self, range: Range, other: (Self, Range)) -> Self {
        let held = range.join(other.1);
        let integer = match (self, other.0) {
            (Self::Bottom, fact) | (fact, Self::Bottom) => return fact,
            (Self::Original, _) | (_, Self::Original) => return Self::Original,
            (Self::Literal, Self::Literal) => return Self::Literal,
            (Self::Integer(a), Self::Integer(b)) if a == b => return self,
            (Self::Integer(a), Self::Integer(b)) => match a.exact_common(b) {
                Some(common) if held.fits(common) => return Self::Integer(common),
                _ => a,
            },
            (Self::Literal, Self::Integer(i)) | (Self::Integer(i), _) => i,
        };
        match held {
            Range::Bottom => Self::Integer(integer),
            Range::Unknown => Self::Original,
            Range::Bounds(held) => match held.register(integer) {
                Some(register) => Self::Integer(register),
                None => Self::Original,
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures if out.0 == self { out.1 == range && !(self is Literal && demand is Truncated && range is Unknown) } else {
        out.0 matches Self::Integer(r) && range.le(out.1) && Range::Bounds(r.limits()).le(out.1) && !range.le(Range::Bounds(r.limits())) }))]
    pub(super) fn held_by(self, range: Range, demand: Demand) -> (Self, Range) {
        match (self, demand, demand.register()) {
            (Self::Literal, Demand::Truncated(_), Some(register)) if !range.fits(register) => {
                (Self::Integer(register), range.or_truncated(register))
            }
            _ => (self, range),
        }
    }
}
