//! Mapping between pliron builtin types and Wasm value types.
use pliron::{
    builtin::{
        attr_interfaces::TypedAttrInterface,
        attributes::{FPDoubleAttr, FPSingleAttr, IntegerAttr},
        ops::ConstantOp,
        types::{FP32Type, FP64Type, IntegerType, Signedness},
    },
    context::Context,
    r#type::{TypeHandle, Typed},
    utils::apint::APInt,
    value::Value,
};
use pliron_control::schema::ResultType;
use std::num::NonZeroUsize;

/// The value types the dialect computes with, in the order function bodies declare their locals.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum ValType {
    I32,
    I64,
    F32,
    F64,
}

impl From<ValType> for wasm_encoder::ValType {
    fn from(ty: ValType) -> Self {
        match ty {
            ValType::I32 => Self::I32,
            ValType::I64 => Self::I64,
            ValType::F32 => Self::F32,
            ValType::F64 => Self::F64,
        }
    }
}

impl ResultType for ValType {
    fn get(self, ctx: &Context) -> TypeHandle {
        match self {
            Self::I32 => IntegerType::get(ctx, 32, Signedness::Signless).into(),
            Self::I64 => IntegerType::get(ctx, 64, Signedness::Signless).into(),
            Self::F32 => FP32Type::get(ctx).into(),
            Self::F64 => FP64Type::get(ctx).into(),
        }
    }

    fn matches(self, ctx: &Context, ty: TypeHandle) -> bool {
        val_type(ctx, ty) == Some(self)
    }
}

/// The Wasm value type of a pliron type: signless `i32`/`i64`, `fp32`, `fp64`.
pub(crate) fn val_type(ctx: &Context, ty: TypeHandle) -> Option<ValType> {
    let ty = ty.deref(ctx);
    if let Some(int) = ty.downcast_ref::<IntegerType>() {
        if int.signedness() != Signedness::Signless {
            return None;
        }
        return match int.width() {
            32 => Some(ValType::I32),
            64 => Some(ValType::I64),
            _ => None,
        };
    }
    if ty.is::<FP64Type>() {
        Some(ValType::F64)
    } else if ty.is::<FP32Type>() {
        Some(ValType::F32)
    } else {
        None
    }
}

pub(crate) fn is_i32(ctx: &Context, value: Value) -> bool {
    val_type(ctx, value.get_type(ctx)) == Some(ValType::I32)
}

/// Bit width of `i32`.
pub(crate) const I32_BITS: NonZeroUsize = NonZeroUsize::new(32).expect("32 is non-zero");
/// Bit width of `i64`.
pub(crate) const I64_BITS: NonZeroUsize = NonZeroUsize::new(64).expect("64 is non-zero");

/// A signless integer attribute of `bits` width holding `value`.
pub(crate) fn integer_attr(ctx: &Context, bits: NonZeroUsize, value: u64) -> IntegerAttr {
    let ty = IntegerType::get(ctx, bits.get() as u32, Signedness::Signless);
    IntegerAttr::new(ty, APInt::from_u64(value, bits))
}

/// Construct the zero value of a core Wasm numeric type.
pub fn zero_constant(ctx: &mut Context, ty: TypeHandle) -> ConstantOp {
    let attr: Box<dyn TypedAttrInterface> = match val_type(ctx, ty) {
        Some(ValType::I64) => Box::new(integer_attr(ctx, I64_BITS, 0)),
        Some(ValType::F32) => Box::new(FPSingleAttr::from(0.0f32)),
        Some(ValType::F64) => Box::new(FPDoubleAttr::from(0.0f64)),
        _ => Box::new(integer_attr(ctx, I32_BITS, 0)),
    };
    ConstantOp::new(ctx, attr)
}
