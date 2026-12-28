use super::{CellKind, Ty, TyKind};

use perry_mir::{
    Absence,
    domain::{Bound, Class, Values, fits_i32},
};

impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.describes(id,out)))]
    pub(crate) fn observation(self, id: Ty) -> Values {
        use TyKind::*;
        #[cfg(verus_keep_ghost)]
        proof_decl! { crate::domain::bounds(); }
        let (class, refinement) = match self {
            Bottom | Never => return Values::EMPTY,
            Null | Void => {
                return Values {
                    absent: Some(if matches!(self, Null) {
                        Absence::Null
                    } else {
                        Absence::Undefined
                    }),
                    ..Values::EMPTY
                };
            }
            Open | Union(_) | TypeVar(_) => return Values::UNKNOWN,
            Dynamic => {
                return Values {
                    present: Some(Bound {
                        class: Class::Dynamic,
                        refinement: None,
                    }),
                    absent: Some(Absence::Both),
                    missing: false,
                };
            }
            Boolean => (Class::Boolean, None),
            Int32 => (Class::Int32, None),
            Number => (Class::Number, None),
            String => (Class::String, None),
            BigInt => (Class::BigInt, None),
            other => {
                let class = match other {
                    BooleanLiteral(_) => Class::Boolean,
                    NumberLiteral(n) => {
                        if fits_i32(n) {
                            Class::Int32
                        } else {
                            Class::Number
                        }
                    }
                    Literal(_) => Class::String,
                    Object { .. } | ClassInst(_) => Class::Record,
                    Variant(_) => Class::Variant,
                    Promise(..)
                    | Cell {
                        kind: CellKind::Promise,
                        ..
                    } => Class::Promise,
                    Array(_) | Tuple(_) | Cell { .. } => Class::List,
                    Signature { .. } | Func(_) | ClassConstructor(_) => Class::Callable,
                    _ => Class::Other,
                };
                (class, Some(id.0))
            }
        };
        Values {
            present: Some(Bound { class, refinement }),
            ..Values::EMPTY
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.0==id))]
    pub(crate) fn from_refinement(id: u32) -> Self {
        Self(id)
    }
}
