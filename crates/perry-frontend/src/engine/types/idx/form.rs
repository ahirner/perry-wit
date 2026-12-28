use super::{CellKind, FuncIdentity, Ty, TyKind};
use perry_mir::{Absent, ValueClass, ValueKind};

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

impl CellKind {
    pub(crate) fn is_array(self) -> bool {
        matches!(self, Self::Array | Self::LocalArray)
    }
    pub(crate) fn is_promise(self) -> bool {
        matches!(self, Self::Promise)
    }
}

impl TyKind {
    pub(in crate::engine) fn is_array(&self) -> bool {
        matches!(self, Self::Array(_)) || self.is_array_cell()
    }

    pub(in crate::engine) fn is_array_cell(&self) -> bool {
        matches!(self, Self::Cell { kind, .. } if kind.is_array())
    }

    pub(crate) fn function(self) -> Option<FuncIdentity> {
        match self {
            Self::Func(f) => Some(f),
            _ => None,
        }
    }

    pub(in crate::engine) fn is_promise(&self) -> bool {
        matches!(
            self,
            Self::Promise(..)
                | Self::Cell {
                    kind: CellKind::Promise,
                    ..
                }
        )
    }

    pub(crate) fn scalar(self) -> Option<ValueKind> {
        self.direct()?.scalar()
    }

    pub(crate) fn known_class(self) -> Option<ValueClass> {
        use ValueKind as K;
        match self {
            Self::Void => Some(Absent::Undefined.class()),
            Self::Null => Some(Absent::Null.class()),
            Self::Symbol => Some(ValueClass::Symbol),
            Self::ClassConstructor(_) => K::Callable.class(),
            Self::Object { .. } | Self::Tuple(_) | Self::ClassInst(_) => K::Record.class(),
            Self::Regex(_) => K::Regex.class(),
            form if form.is_array() => K::Array.class(),
            _ => self.direct()?.class(),
        }
    }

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
