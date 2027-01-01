//! How MIR types are represented in Wasm values and memory slots.
pub(crate) use perry_abi::layout::descriptor::Repr;
pub(crate) use perry_mir::optional_value as optional_inner;

use perry_mir::{ByteInputType, SlotType, TransferType, is_reference_type};
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    builtin::{
        attributes::FPDoubleAttr,
        ops::ConstantOp,
        types::{FP64Type, IntegerType, Signedness},
    },
    context::Context,
    operation::Operation,
    printable::Printable,
    r#type::TypeHandle,
    value::Value,
};
use pliron_wasm::attrs::MemKind;

pub(crate) fn i32_type(ctx: &Context) -> TypeHandle {
    IntegerType::get(ctx, 32, Signedness::Signless).into()
}

/// The value of `value` when it is a constant non-zero `i32` integer, as a divisor.
pub(crate) fn nonzero_i32_constant(ctx: &Context, value: Value) -> Option<i32> {
    let op = value.defining_op()?;
    let constant = Operation::get_op::<ConstantOp>(op, ctx)?;
    let attr = constant.get_attr_builtin_constant_value(ctx)?;
    let double = f64::from(attr.downcast_ref::<FPDoubleAttr>()?.clone());
    let integer = double as i32;
    (integer != 0 && f64::from(integer) == double).then_some(integer)
}

pub(crate) fn repr(ctx: &Context, ty: TypeHandle) -> Result<Repr> {
    let ty = perry_mir::present_type(ctx, ty);
    let deref = ty.deref(ctx);
    if deref.is::<perry_mir::ValueUnionType>() {
        return Ok(Repr::VALUE_UNION);
    }
    if is_reference_type(ctx, ty)
        || deref.is::<perry_mir::JsonChoiceType>()
        || deref.is::<perry_mir::JsonLiteralType>()
        || deref.is::<ByteInputType>()
        || deref.is::<TransferType>()
        || deref.is::<SlotType>()
    {
        return Ok(Repr::Ref);
    }
    if let Some((kind, detail)) = perry_mir::JsonSchema::scalar_descriptor(ctx, ty) {
        return Ok(Repr::decode(kind, detail));
    }
    bail_internal!("type {} has no Wasm representation", ty.disp(ctx))
}

pub(crate) fn wasm_type(ctx: &Context, ty: TypeHandle) -> Result<TypeHandle> {
    Ok(match slot_kind(ctx, ty)? {
        MemKind::F64 => FP64Type::get(ctx).into(),
        MemKind::I64 => IntegerType::get(ctx, 64, Signedness::Signless).into(),
        _ => i32_type(ctx),
    })
}

pub(crate) fn slot_kind(ctx: &Context, ty: TypeHandle) -> Result<MemKind> {
    Ok(memory_kind(repr(ctx, ty)?))
}

pub(crate) fn is_traced(ctx: &Context, ty: TypeHandle) -> Result<bool> {
    Ok(repr(ctx, ty)?.elements() == perry_abi::layout::array::Elements::References)
}

pub(crate) fn memory_kind(repr: Repr) -> MemKind {
    match repr {
        Repr::F64 | Repr::Boxed => MemKind::F64,
        Repr::Integer(domain) if domain.bits() == 64 => MemKind::I64,
        Repr::Integer(_) | Repr::Bool | Repr::Ref => MemKind::I32,
    }
}

pub(crate) fn signature(
    ctx: &Context,
    types: impl IntoIterator<Item = TypeHandle>,
) -> Result<Vec<TypeHandle>> {
    types.into_iter().map(|ty| wasm_type(ctx, ty)).collect()
}
