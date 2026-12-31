//! Fixed-width numeric domains and arbitrary-width `BigInt` magnitudes.
use crate::signatures::Ty;
use perry_abi::layout::numeric::Integer;
use pliron::{
    builtin::{
        attributes::IntegerAttr,
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    common_traits::Verify,
    context::Context,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, TypedHandle},
    utils::apint::{APInt, bw},
};
use pliron_control::op_schema;

/// Numeric uses of signless indices are signed. Predicates have no numeric domain.
pub fn integer_domain(ctx: &Context, ty: TypeHandle) -> Option<Integer> {
    let ty = ty.deref(ctx);
    let integer = ty.downcast_ref::<IntegerType>()?;
    Integer::new(integer.width(), !integer.is_unsigned())
}

pub fn integer_type(ctx: &Context, domain: Integer) -> TypedHandle<IntegerType> {
    let sign = if domain.signed() {
        Signedness::Signed
    } else {
        Signedness::Unsigned
    };
    IntegerType::get(ctx, domain.bits(), sign)
}

pub(crate) trait MirInteger: Sized {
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
        integer_domain(ctx, ty)
    }

    fn ty(self, ctx: &Context) -> TypeHandle {
        integer_type(ctx, self).into()
    }

    /// The constant of this domain holding the two's-complement `bits`.
    fn constant(self, ctx: &mut Context, bits: u64) -> ConstantOp {
        let ty = integer_type(ctx, self);
        let value = APInt::from_u64(bits, bw(self.bits() as usize));
        ConstantOp::new(ctx, Box::new(IntegerAttr::new(ty, value)))
    }
}

op_schema! {
    pub BigIntConstOp() -> infallible;
    name = "perry.bigint_const";
    format = "attr($perry_integer_value, $IntegerAttr) ` : ` type($0)";
    constructors { pub new(magnitude: IntegerAttr) => infer(); }
    attribute(magnitude, perry_integer_value: IntegerAttr, get_attr_perry_integer_value, set_attr_perry_integer_value) = magnitude;
    result(ctx): Ty = Ty::BigInt;
    require magnitude.verify(ctx)?;
    check magnitude.get_type().deref(ctx).is_unsigned() => "needs an unsigned magnitude";
}

impl BigIntConstOp {
    pub(crate) fn magnitude(&self, ctx: &Context) -> Option<u64> {
        let value = self.get_attr_perry_integer_value(ctx)?;
        (value.get_type().deref(ctx).width() <= 64).then(|| value.value().to_u64())
    }
}
