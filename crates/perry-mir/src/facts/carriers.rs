use super::{Integer, Range};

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
}
