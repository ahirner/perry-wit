//! Fixed-width numeric domains and arbitrary-width `BigInt` magnitudes.
use crate::operation_schema::op_schema;
use crate::signatures::Ty;
use perry_abi::layout::numeric::Integer;
use pliron::builtin::types::{IntegerType, Signedness};
use pliron::r#type::{TypeHandle, TypedHandle};
use pliron::{
    builtin::attributes::IntegerAttr, common_traits::Verify, context::Context, op::Op,
    operation::Operation, result::Result,
};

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

op_schema! {
    pub BigIntConstOp() -> infallible;
    name = "perry.bigint_const";
    format = "attr($perry_integer_value, $IntegerAttr) ` : ` type($0)";
    attributes = (perry_integer_value: IntegerAttr);
    constructors { pub new(magnitude: IntegerAttr) => infer(); }
    attribute(magnitude, get_attr_perry_integer_value, set_attr_perry_integer_value) = magnitude => InvalidConstant;
    result(ctx): Ty = Ty::BigInt;
    error = InvalidConstant;
    require magnitude.verify(ctx)?;
    check magnitude.get_type().deref(ctx).is_unsigned() => InvalidConstant;
}

impl BigIntConstOp {
    pub(crate) fn magnitude(&self, ctx: &Context) -> Option<u64> {
        let value = self.get_attr_perry_integer_value(ctx)?;
        (value.get_type().deref(ctx).width() <= 64).then(|| value.value().to_u64())
    }
}

#[derive(Debug, thiserror::Error)]
#[error("bigint constant needs an unsigned magnitude and a bigint result")]
struct InvalidConstant;
