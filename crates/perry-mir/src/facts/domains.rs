//! Numeric domains and range operations used by the compositional solver.
use super::{Integer, Interval, Presence, State};
use crate::attrs::Integral;
use pliron::{
    builtin::{
        attributes::IntegerAttr,
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    context::Context,
    r#type::{TypeHandle, Typed},
    utils::apint::{APInt, bw},
    value::Value,
};

impl Presence {
    pub(super) fn declared(ctx: &Context, ty: TypeHandle) -> Self {
        let view = ty.deref(ctx);
        if !view.is::<crate::types::OptionalType>() {
            return Self {
                present: !view.is::<crate::NeverType>(),
                absent: None,
            };
        }
        drop(view);
        let carrier = crate::types::Carrier::of(ctx, ty);
        Self {
            present: !carrier.present.deref(ctx).is::<crate::NeverType>(),
            absent: carrier.absent,
        }
    }
}

pub(super) trait MirInteger: Sized {
    fn from_type(ctx: &Context, ty: TypeHandle) -> Option<Self>;
    fn ty(self, ctx: &Context) -> TypeHandle;
    fn constant(self, ctx: &mut Context, bits: u64) -> ConstantOp;
}

impl MirInteger for Integer {
    fn from_type(ctx: &Context, ty: TypeHandle) -> Option<Self> {
        // Index and status carriers impose no arithmetic constraint.
        let view = ty.deref(ctx);
        let integer = view.downcast_ref::<IntegerType>()?;
        if integer.signedness() == Signedness::Signless {
            return None;
        }
        drop(view);
        crate::integer_domain(ctx, ty)
    }

    fn ty(self, ctx: &Context) -> TypeHandle {
        crate::integer_type(ctx, self).into()
    }

    /// The constant of this domain holding the two's-complement `bits`.
    fn constant(self, ctx: &mut Context, bits: u64) -> ConstantOp {
        let ty = crate::integer_type(ctx, self);
        let value = APInt::from_u64(bits, bw(self.bits() as usize));
        ConstantOp::new(ctx, Box::new(IntegerAttr::new(ty, value)))
    }
}

impl Integral {
    pub(super) fn interval(self) -> Interval {
        let (Self::Literal(value) | Self::Bound(value)) = self;
        Interval::point(value)
    }
}

pub(super) fn comparison_domain(
    ctx: &Context,
    state: &State,
    inputs: &[Value; 2],
) -> Option<Integer> {
    let [a, b] = *inputs;
    let optional = crate::types::absence(ctx, a.get_type(ctx)).is_some()
        || crate::types::absence(ctx, b.get_type(ctx)).is_some();
    state.value(a).comparison(state.value(b), optional)
}
