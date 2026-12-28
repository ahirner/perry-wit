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
        use perry_mir::{Primitive, domain::Class};
        let Class::Scalar(p) = self.observation(Ty::BOTTOM).present?.class else {
            return None;
        };
        Some(match p {
            Primitive::Int32 | Primitive::Number => ValueKind::Number,
            Primitive::Boolean => ValueKind::Boolean,
            Primitive::String => ValueKind::String,
            Primitive::BigInt => ValueKind::BigInt,
        })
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
