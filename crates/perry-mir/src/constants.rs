//! Scalar semantics for pliron's sparse conditional constant propagation.
use crate::{
    BinaryKind,
    attrs::NumericConstant,
    control::{BrOp, CondBrOp},
    scalar::{BinaryOp, CompareOp, NumericCastOp},
};
use pliron::{
    attribute::AttrObj,
    basic_block::BasicBlock,
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::{BranchOpInterface, OneResultInterface},
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    derive::op_interface_impl,
    irbuild::{IRStatus, rewriter::Rewriter},
    op::Op,
    opts::constants::{BranchOpFoldInterface, ConstFoldInterface},
    r#type::Typed,
    utils::apint::{APInt, bw},
};
use std::cmp::Ordering::{Equal, Greater, Less};

/// Whether `value` comes from a constant op: an immediate or static data that any function can
/// recreate and the collector never needs to find.
pub fn is_constant(ctx: &Context, value: &pliron::value::Value) -> bool {
    value.defining_op().is_some_and(|op| {
        crate::is_any::<(
            ConstantOp,
            crate::StringConstOp,
            crate::RegexConstOp,
            crate::BigIntConstOp,
            crate::GlobalOp,
        )>(ctx, op)
    })
}

macro_rules! scalar_folds {
    ($($op:ty),+) => { $(
        #[op_interface_impl]
        impl ConstFoldInterface for $op {
            fn check_fold(&self, ctx: &Context, operands: &[Option<AttrObj>]) -> Vec<Option<AttrObj>> {
                vec![self.folded_constant(ctx, operands)]
            }

            fn fold_in_place(
                &self,
                ctx: &mut Context,
                operands: &[Option<AttrObj>],
                rewriter: &mut dyn Rewriter,
            ) -> IRStatus {
                self.fold_with_materialization(ctx, operands, rewriter)
            }
        }
    )+ };
}

scalar_folds!(BinaryOp, NumericCastOp, CompareOp);

impl BinaryOp {
    fn folded_constant(&self, ctx: &Context, operands: &[Option<AttrObj>]) -> Option<AttrObj> {
        let (lhs, rhs) = (operands[0].as_ref()?, operands[1].as_ref()?);
        if let (Some(lhs), Some(rhs)) = (
            lhs.downcast_ref::<FPDoubleAttr>(),
            rhs.downcast_ref::<FPDoubleAttr>(),
        ) {
            let (lhs, rhs) = (f64::from(lhs.clone()), f64::from(rhs.clone()));
            let result = match self.kind(ctx) {
                BinaryKind::Add => lhs + rhs,
                BinaryKind::Sub => lhs - rhs,
                BinaryKind::Mul => lhs * rhs,
                BinaryKind::Div => lhs / rhs,
                BinaryKind::Rem => lhs % rhs,
            };
            return Some(Box::new(FPDoubleAttr::from(result)));
        }
        let (lhs, rhs) = (
            lhs.downcast_ref::<IntegerAttr>()?,
            rhs.downcast_ref::<IntegerAttr>()?,
        );
        let result = match self.kind(ctx) {
            BinaryKind::Add => lhs.value().add(&rhs.value()),
            BinaryKind::Sub => lhs.value().sub(&rhs.value()),
            BinaryKind::Mul => lhs.value().mul(&rhs.value()),
            BinaryKind::Div | BinaryKind::Rem => return None,
        };
        Some(Box::new(IntegerAttr::new(lhs.get_type(), result)))
    }
}

impl NumericCastOp {
    fn folded_constant(&self, ctx: &Context, operands: &[Option<AttrObj>]) -> Option<AttrObj> {
        let input = operands[0].as_ref()?;
        let target = self.get_result(ctx).get_type(ctx);
        Some(converted(ctx, input.as_ref(), target)?)
    }
}

/// Fold scalar casts at construction so literal limits reach the range analysis.
pub fn cast_number(
    ctx: &mut Context,
    v: pliron::value::Value,
    target: pliron::r#type::TypeHandle,
) -> Ptr<pliron::operation::Operation> {
    let literal = v
        .defining_op()
        .and_then(|op| pliron::operation::Operation::get_op::<ConstantOp>(op, ctx))
        .and_then(|op| converted(ctx, &**op.get_attr_builtin_constant_value(ctx)?, target));
    match literal {
        Some(attr) => ConstantOp::new(ctx, attr).get_operation(),
        None => NumericCastOp::new(ctx, v, target).get_operation(),
    }
}

fn converted(
    ctx: &Context,
    input: &dyn pliron::attribute::Attribute,
    target: pliron::r#type::TypeHandle,
) -> Option<Box<dyn pliron::builtin::attr_interfaces::TypedAttrInterface>> {
    if target.deref(ctx).is::<crate::types::BigIntType>() {
        return None;
    }
    if target.deref(ctx).is::<crate::types::NumericType>() {
        return Some(Box::new(NumericConstant::from_scalar(ctx, input)?));
    }
    use perry_abi::number::Number;
    let number = NumericConstant::of(ctx, input)?.number();
    let Some(target) = crate::typed::<IntegerType>(ctx, target) else {
        return Some(Box::new(FPDoubleAttr::from(number.as_f64())));
    };
    let integer = target.deref(ctx);
    let bits = match number {
        Number::Signed(value) => value as u64,
        Number::Unsigned(value) => value,
        Number::Float(_) if integer.width() <= 32 => number.to_int32() as u64,
        Number::Float(value) if integer.is_unsigned() => value as u64,
        Number::Float(value) => value as i64 as u64,
    };
    Some(Box::new(IntegerAttr::new(
        target,
        APInt::from_u64(bits, bw(integer.width() as usize)),
    )))
}

impl CompareOp {
    fn folded_constant(&self, ctx: &Context, operands: &[Option<AttrObj>]) -> Option<AttrObj> {
        let kind = self.kind(ctx);
        let ty = self.get_operation().deref(ctx).get_operand(0).get_type(ctx);
        let result = if let Some(ty) = crate::typed::<IntegerType>(ctx, ty) {
            let ty = ty.deref(ctx);
            use perry_abi::layout::numeric::Interval;
            let bits = ty.width();
            let unsigned = ty.is_unsigned() || bits == 1;
            let integer = |attr: &Option<AttrObj>| {
                Some(attr.as_ref()?.downcast_ref::<IntegerAttr>()?.value())
            };
            if bits > 64 {
                let (a, b) = (integer(&operands[0])?, integer(&operands[1])?);
                let less = if unsigned { APInt::ult } else { APInt::slt };
                kind.accepts(Some(if a == b {
                    Equal
                } else if less(&a, &b) {
                    Less
                } else {
                    Greater
                }))
            } else {
                let bounds = |operand: &Option<AttrObj>| {
                    if operand.is_some() {
                        let value = integer(operand)?;
                        Some(Interval::point(if unsigned {
                            value.to_u64() as i128
                        } else {
                            value.to_i128()
                        }))
                    } else if unsigned {
                        Some(Interval {
                            lower: 0,
                            upper: (1i128 << bits) - 1,
                        })
                    } else {
                        let sign = 1i128 << (bits - 1);
                        Some(Interval {
                            lower: -sign,
                            upper: sign - 1,
                        })
                    }
                };
                let [less, equal, greater] = [Less, Equal, Greater].map(|o| kind.accepts(Some(o)));
                bounds(&operands[0])?.compare(bounds(&operands[1])?, less, equal, greater)?
            }
        } else {
            let number =
                |attr: &Option<AttrObj>| Some(NumericConstant::of(ctx, attr.as_deref()?)?.number());
            kind.accepts(number(&operands[0])?.order(number(&operands[1])?))
        };
        Some(Box::new(integer_attr(ctx, 1, u64::from(result))))
    }
}

/// Build a signless integer constant attribute of `bits` width.
fn integer_attr(ctx: &Context, bits: u32, value: u64) -> IntegerAttr {
    let ty = IntegerType::get(ctx, bits, Signedness::Signless);
    IntegerAttr::new(ty, APInt::from_u64(value, bw(bits as usize)))
}

/// Build a signless integer `ConstantOp` of `bits` width.
pub fn integer_constant(ctx: &mut Context, bits: u32, value: u64) -> ConstantOp {
    let attr = integer_attr(ctx, bits, value);
    ConstantOp::new(ctx, Box::new(attr))
}

#[op_interface_impl]
impl BranchOpFoldInterface for BrOp {
    fn check_fold(&self, ctx: &Context, _: &[Option<AttrObj>]) -> Vec<Ptr<BasicBlock>> {
        self.get_operation().deref(ctx).successors().collect()
    }

    fn fold_in_place(
        &self,
        _: &mut Context,
        _: &[Option<AttrObj>],
        _: &mut dyn Rewriter,
    ) -> IRStatus {
        IRStatus::Unchanged
    }
}

fn constant_successor(operands: &[Option<AttrObj>]) -> Option<usize> {
    let condition = operands[0].as_ref()?.downcast_ref::<IntegerAttr>()?;
    Some(usize::from(condition.value().is_zero()))
}

#[op_interface_impl]
impl BranchOpFoldInterface for CondBrOp {
    fn check_fold(&self, ctx: &Context, operands: &[Option<AttrObj>]) -> Vec<Ptr<BasicBlock>> {
        let op = self.get_operation().deref(ctx);
        match constant_successor(operands) {
            Some(index) => vec![op.get_successor(index)],
            None => op.successors().collect(),
        }
    }

    fn fold_in_place(
        &self,
        ctx: &mut Context,
        operands: &[Option<AttrObj>],
        rewriter: &mut dyn Rewriter,
    ) -> IRStatus {
        let Some(successor) = constant_successor(operands) else {
            return IRStatus::Unchanged;
        };
        let destination = self.get_operation().deref(ctx).get_successor(successor);
        let branch =
            BrOp::new(ctx, destination, self.successor_operands(ctx, successor)).get_operation();
        rewriter.insert_operation(ctx, branch);
        rewriter.replace_operation(ctx, self.get_operation(), branch);
        IRStatus::Changed
    }
}
