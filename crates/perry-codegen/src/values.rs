//! Multi-carrier lowering for MIR values whose runtime representation uses a register pair.
use crate::repr::wasm_type;
use perry_wit_diagnostics::{Result, internal};
use pliron::{
    builtin::types::{IntegerType, Signedness},
    context::Context,
    r#type::TypeHandle,
};

#[derive(Clone, Copy)]
pub(crate) enum Carriers<T> {
    Scalar(T),
    Numeric { tag: T, payload: T },
}

impl<T> From<T> for Carriers<T> {
    fn from(value: T) -> Self {
        Self::Scalar(value)
    }
}

impl<T: Copy> Carriers<T> {
    pub(crate) fn scalar(self) -> Result<T> {
        match self {
            Self::Scalar(value) => Ok(value),
            Self::Numeric { .. } => Err(internal!(
                "numeric alternatives require both register carriers"
            )),
        }
    }

    /// The `(tag, payload)` pair of a numeric alternative.
    pub(crate) fn numeric(self) -> Result<(T, T)> {
        match self {
            Self::Numeric { tag, payload } => Ok((tag, payload)),
            Self::Scalar(_) => Err(internal!("numeric alternatives require a tagged carrier")),
        }
    }

    pub(crate) fn iter(self) -> impl Iterator<Item = T> {
        let (first, second) = match self {
            Self::Scalar(value) => (value, None),
            Self::Numeric { tag, payload } => (tag, Some(payload)),
        };
        std::iter::once(first).chain(second)
    }

    pub(crate) fn try_map<U>(self, mut f: impl FnMut(T) -> Result<U>) -> Result<Carriers<U>> {
        Ok(match self {
            Self::Scalar(value) => Carriers::Scalar(f(value)?),
            Self::Numeric { tag, payload } => Carriers::Numeric {
                tag: f(tag)?,
                payload: f(payload)?,
            },
        })
    }

    pub(crate) fn map<U>(self, mut f: impl FnMut(T) -> U) -> Carriers<U> {
        match self {
            Self::Scalar(value) => Carriers::Scalar(f(value)),
            Self::Numeric { tag, payload } => Carriers::Numeric {
                tag: f(tag),
                payload: f(payload),
            },
        }
    }

    pub(crate) fn zip<U: Copy>(self, other: Carriers<U>) -> Result<Carriers<(T, U)>> {
        match (self, other) {
            (Self::Scalar(a), Carriers::Scalar(b)) => Ok(Carriers::Scalar((a, b))),
            (
                Self::Numeric {
                    tag: at,
                    payload: ap,
                },
                Carriers::Numeric {
                    tag: bt,
                    payload: bp,
                },
            ) => Ok(Carriers::Numeric {
                tag: (at, bt),
                payload: (ap, bp),
            }),
            _ => Err(internal!("carrier shape mismatch")),
        }
    }
}

pub(crate) fn is_numeric_type(ctx: &Context, ty: TypeHandle) -> bool {
    crate::repr::repr(ctx, ty).is_ok_and(|r| r == crate::repr::Repr::Numeric)
}

pub(crate) fn carriers(ctx: &Context, ty: TypeHandle) -> Result<Carriers<TypeHandle>> {
    if is_numeric_type(ctx, ty) {
        Ok(Carriers::Numeric {
            tag: IntegerType::get(ctx, 32, Signedness::Signless).into(),
            payload: IntegerType::get(ctx, 64, Signedness::Signless).into(),
        })
    } else {
        Ok(Carriers::Scalar(wasm_type(ctx, ty)?))
    }
}

pub(crate) fn signature(
    ctx: &Context,
    types: impl IntoIterator<Item = TypeHandle>,
) -> Result<Vec<TypeHandle>> {
    let mut result = Vec::new();
    for ty in types {
        result.extend(carriers(ctx, ty)?.iter());
    }
    Ok(result)
}
