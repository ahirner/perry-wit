use super::{Ty, TyKind};
use perry_mir::ValueKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ScalarEquality {
    SameKind,
    Unequal,
    Numeric,
}

pub(crate) fn scalar_equality(
    left: Option<ValueKind>,
    right: Option<ValueKind>,
    loose: bool,
) -> Option<ScalarEquality> {
    let a = left?.scalar()?;
    let b = right?.scalar()?;
    Some(if a == b {
        ScalarEquality::SameKind
    } else if loose {
        ScalarEquality::Numeric
    } else {
        ScalarEquality::Unequal
    })
}

impl TyKind {
    pub(crate) fn direct(self) -> Option<ValueKind> {
        use ValueKind as K;
        match self {
            Self::Number | Self::NumberLiteral(_) | Self::Int32 => Some(K::Number),
            Self::String | Self::Literal(_) => Some(K::String),
            Self::Boolean | Self::BooleanLiteral(_) => Some(K::Boolean),
            Self::BigInt => Some(K::BigInt),
            Self::Func(_) => Some(K::Callable),
            _ => None,
        }
    }

    pub(crate) fn widened(self, ty: Ty) -> Ty {
        match self {
            Self::Literal(_) => Ty::STRING,
            Self::NumberLiteral(_) => Ty::NUMBER,
            Self::BooleanLiteral(_) => Ty::BOOLEAN,
            _ => ty,
        }
    }
}
