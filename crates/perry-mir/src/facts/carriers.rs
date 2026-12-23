use super::{Integer, Range, Repr};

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

    pub(super) fn needs_numeric(self, preserves_integer: bool) -> bool {
        match self {
            Self::Integer(i) => !preserves_integer && !Repr::F64.holds(i),
            _ => self == Self::Numeric,
        }
    }

    pub(super) fn needs_lossless_64(self) -> bool {
        self.needs_numeric(false)
    }
}
