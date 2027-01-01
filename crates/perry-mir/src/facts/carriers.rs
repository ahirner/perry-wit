use super::{Integer, Range};
use crate::join::Monotone;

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
/// terminal. Later integer consumers convert at their uses instead of retyping the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Demand {
    #[default]
    None,
    Truncated(Width),
    Observed(Option<Width>),
    Original,
}

impl Demand {
    pub(super) fn requirement(self) -> Option<Width> {
        match self {
            Self::Truncated(width) => Some(width),
            Self::Observed(width) => width,
            Self::None | Self::Original => None,
        }
    }

    pub(super) fn register(self) -> Option<Integer> {
        match self.requirement()? {
            Width::Fixed(integer) => Some(integer.register()),
            Width::Mixed if matches!(self, Self::Truncated(_)) => Some(Integer::U64),
            Width::Mixed => None,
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

/// Literal integer values are eligible for specialization, but do not themselves impose
/// wrapping semantics on an unconstrained TypeScript computation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Fact {
    #[default]
    Bottom,
    Literal,
    Integer(Integer),
    Original,
}

impl Fact {
    pub(super) fn cast_range(self, range: Range, domain: Integer) -> Range {
        match self {
            Self::Original => Range::Bounds(domain.limits()),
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

    pub(super) fn held_by(self, range: Range, demand: Demand) -> (Self, Range) {
        match (self, demand, demand.register()) {
            (Self::Literal, Demand::Truncated(_), Some(register)) if !range.fits(register) => {
                (Self::Integer(register), range.or_truncated(register))
            }
            _ => (self, range),
        }
    }
}

#[test]
fn narrowing_a_literal_cannot_narrow_an_observed_join_or_rule_out_nan() {
    let wide = Range::point(1 << 40);
    let (word, range) = Fact::Literal.held_by(wide, Demand::Truncated(Width::Fixed(Integer::I32)));
    assert!(wide.is_subset_of(range));
    let joined = word.joined(range, (Fact::Integer(Integer::I16), Range::point(-1)));
    assert_eq!(joined, Fact::Integer(Integer::I64));
    assert_eq!(
        Fact::Original.cast_range(Range::point(1), Integer::I32),
        Range::Bounds(Integer::I32.limits())
    );
}
