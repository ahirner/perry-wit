use super::Fact;
use crate::{
    ArrayType, OptionalType,
    semantics::{OperationKind, Projection},
};
use pliron::{
    context::Context,
    r#type::{TypeHandle, Typed},
    value::Value,
};
impl Projection {
    pub(super) fn payload(&self, ctx: &Context, base: TypeHandle) -> Option<TypeHandle> {
        match self {
            Self::Field(slot) => slot.field_type(ctx, base),
            Self::Element { .. } => Some(base.deref(ctx).downcast_ref::<ArrayType>()?.element()),
            Self::Present | Self::Cast | Self::ToNumber => crate::types::optional_value(ctx, base),
            Self::Wrap => Some(base),
        }
    }

    pub(super) fn project(
        &self,
        ctx: &Context,
        base: TypeHandle,
        ty: TypeHandle,
    ) -> Option<TypeHandle> {
        let payload = self.payload(ctx, base)?;
        let absence = match self {
            Self::Element { optional: true } => crate::Absence::Undefined,
            Self::Wrap | Self::Cast => crate::types::absence(ctx, ty)?,
            _ => return Some(payload),
        };
        Some(OptionalType::get_with(ctx, payload, absence).into())
    }
}

pub(super) enum Retyping {
    Scalar,
    Numeric,
    Keep,
    Project(Value, Projection),
}

impl Retyping {
    pub(super) fn of(ctx: &Context, state: &super::State, value: Value) -> Self {
        Self::of_kind(ctx, state, value, None)
    }

    pub(super) fn of_kind(
        ctx: &Context,
        state: &super::State,
        value: Value,
        known_kind: Option<OperationKind>,
    ) -> Self {
        use crate::intrinsics::Intrinsic;
        let rule = if value.get_type(ctx).deref(ctx).is::<OptionalType>() {
            Self::Numeric
        } else {
            Self::Scalar
        };
        let Some(op) = value.defining_op() else {
            return rule;
        };
        let kind = known_kind.unwrap_or_else(|| OperationKind::classify(ctx, op));
        let intrinsic = match kind {
            OperationKind::Project(read) => {
                return Self::Project(op.deref(ctx).get_operand(0), read);
            }
            OperationKind::Load | OperationKind::Await => return Self::Keep,
            OperationKind::Intrinsic(i) => i,
            _ => return rule,
        };
        if matches!(
            intrinsic,
            Intrinsic::BigIntNegate | Intrinsic::BytesAt | Intrinsic::ParseInt
        ) || intrinsic.int32_operands()
        {
            return rule;
        }
        if !intrinsic.preserves_integers() {
            return Self::Keep;
        }
        if op
            .deref(ctx)
            .operands()
            .all(|input| state.representation(input).is_some())
        {
            rule
        } else if state.fact(value) == Fact::Numeric {
            Self::Numeric
        } else {
            Self::Keep
        }
    }
}
