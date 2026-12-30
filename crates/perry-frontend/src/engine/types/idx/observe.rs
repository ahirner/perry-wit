use super::{Aggregate, Ty, TyKind};

use perry_mir::{
    Absence, Primitive,
    domain::{Bound, Class, Values, fits_i32},
};

impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.denotes(id)))]
    pub(crate) fn observation(self, id: Ty) -> Values {
        use TyKind::*;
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
            Scalar(p) => (Class::Scalar(p), None),
            other => {
                let class = match other {
                    BooleanLiteral(_) => Class::Scalar(Primitive::Boolean),
                    NumberLiteral(n) => {
                        if fits_i32(n) {
                            Class::Scalar(Primitive::Int32)
                        } else {
                            Class::Scalar(Primitive::Number)
                        }
                    }
                    Literal(_) => Class::Scalar(Primitive::String),
                    Fixed(Aggregate::Record(_)) | Indexed { .. } => Class::Record,
                    PromiseView | Promise(..) => Class::Promise,
                    Fixed(Aggregate::Array(_) | Aggregate::Tuple(_)) => Class::List,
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
