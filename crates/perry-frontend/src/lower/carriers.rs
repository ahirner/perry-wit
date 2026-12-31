//! Physical value categories and comparison modes used by MIR lowering.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum DisplayMode {
    String,
    Addition,
    /// The `String` function, which also converts a symbol.
    StringCall,
    Console,
}

pub(super) fn is_integer64(ctx: &Context, ty: TypeHandle) -> bool {
    ty.deref(ctx)
        .downcast_ref::<IntegerType>()
        .is_some_and(|integer| integer.width() == 64)
}

/// `ty` widened to also admit `state`: `T | undefined` from `T`, and `T | null | undefined`
/// from `T | null`.
pub(super) fn admitting(ctx: &Context, ty: TypeHandle, state: Absence) -> TypeHandle {
    if ty.deref(ctx).is::<JsonType>() {
        return ty;
    }
    perry_mir::OptionalType::get_with(ctx, ty, state).into()
}

pub(super) fn result_carrier(
    ctx: &mut Context,
    solved: TypeHandle,
    operands: &[Value],
) -> TypeHandle {
    if operands
        .iter()
        .any(|v| admits_undefined(ctx, v.get_type(ctx)))
    {
        admitting(ctx, solved, Absence::Undefined)
    } else {
        solved
    }
}

pub(super) use perry_mir::ValueKind as Kind;

pub(super) fn kind(ctx: &Context, value: Value) -> Result<Kind> {
    Kind::of(ctx, value.get_type(ctx))
        .ok_or_else(|| Diagnostic::unsupported("unsupported value type in expression"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Side {
    Host,
    Guest,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Equality {
    SameValue,
    SameValueZero,
}
