//! Scalar semantics for pliron's sparse conditional constant propagation.
use crate::{
    attrs::{BinaryKind, CompareKind},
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
    r#type::{TypeHandle, Typed},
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
    (|$op:ident, $ctx:ident, $operands:ident| $($ty:ty => $fold:expr;)+) => { $(
        #[op_interface_impl]
        impl ConstFoldInterface for $ty {
            fn check_fold(&self, $ctx: &Context, $operands: &[Option<AttrObj>]) -> Vec<Option<AttrObj>> {
                let $op = self;
                vec![$fold]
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

scalar_folds! { |op, ctx, operands|
    BinaryOp => fold_binary(op.kind(ctx), operands);
    NumericCastOp => fold_cast(ctx, op.result_type(ctx), operands);
    CompareOp => fold_comparison(ctx, op.kind(ctx), op.get_operation().deref(ctx).get_operand(0).get_type(ctx), operands);
}

fn fold_binary(kind: BinaryKind, operands: &[Option<AttrObj>]) -> Option<AttrObj> {
    let [Some(lhs), Some(rhs)] = operands else {
        return None;
    };
    if let (Some(lhs), Some(rhs)) = (
        lhs.downcast_ref::<FPDoubleAttr>(),
        rhs.downcast_ref::<FPDoubleAttr>(),
    ) {
        let (lhs, rhs) = (f64::from(lhs.clone()), f64::from(rhs.clone()));
        let result = match kind {
            BinaryKind::Add => lhs + rhs,
            BinaryKind::Sub => lhs - rhs,
            BinaryKind::Mul => lhs * rhs,
            BinaryKind::Div => lhs / rhs,
            BinaryKind::Rem => lhs % rhs,
            _ => return None,
        };
        return Some(Box::new(FPDoubleAttr::from(result)));
    }
    let (lhs, rhs) = (
        lhs.downcast_ref::<IntegerAttr>()?,
        rhs.downcast_ref::<IntegerAttr>()?,
    );
    let result = match kind {
        BinaryKind::Add => lhs.value().add(&rhs.value()),
        BinaryKind::Sub => lhs.value().sub(&rhs.value()),
        BinaryKind::Mul => lhs.value().mul(&rhs.value()),
        _ => return None,
    };
    Some(Box::new(IntegerAttr::new(lhs.get_type(), result)))
}

fn fold_cast(ctx: &Context, target: TypeHandle, operands: &[Option<AttrObj>]) -> Option<AttrObj> {
    let input = operands.first()?.as_ref()?;
    if target.deref(ctx).is::<crate::types::BigIntType>() {
        return None;
    }
    let integer = input.downcast_ref::<IntegerAttr>().map(|integer| {
        let value = integer.value();
        if integer.get_type().deref(ctx).signedness() == Signedness::Unsigned {
            (value.to_u64(), value.to_u64() as f64)
        } else {
            (value.to_i64() as u64, value.to_i64() as f64)
        }
    });
    let double = || Some(f64::from(input.downcast_ref::<FPDoubleAttr>()?.clone()));
    let Some(target) = crate::typed::<IntegerType>(ctx, target) else {
        let number = integer.map(|(_, number)| number).or_else(double)?;
        return Some(Box::new(FPDoubleAttr::from(number)));
    };
    let domain = target.deref(ctx);
    let bits = match integer {
        Some((bits, _)) => bits,
        None => match double()? {
            number if domain.width() <= 32 => perry_abi::number::to_int32(number) as u64,
            number if domain.is_unsigned() => number as u64,
            number => number as i64 as u64,
        },
    };
    Some(Box::new(IntegerAttr::new(
        target,
        APInt::from_u64(bits, bw(domain.width() as usize)),
    )))
}

fn fold_comparison(
    ctx: &Context,
    kind: CompareKind,
    ty: TypeHandle,
    operands: &[Option<AttrObj>],
) -> Option<AttrObj> {
    let [lhs, rhs] = operands else { return None };
    let result = if let Some(ty) = crate::typed::<IntegerType>(ctx, ty) {
        let ty = ty.deref(ctx);
        use perry_abi::layout::numeric::Interval;
        let bits = ty.width();
        let unsigned = ty.is_unsigned() || bits == 1;
        let integer =
            |attr: &Option<AttrObj>| Some(attr.as_ref()?.downcast_ref::<IntegerAttr>()?.value());
        if bits > 64 {
            let (a, b) = (integer(lhs)?, integer(rhs)?);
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
            bounds(lhs)?.compare(bounds(rhs)?, less, equal, greater)?
        }
    } else {
        let number = |attr: &Option<AttrObj>| {
            Some(f64::from(
                attr.as_ref()?.downcast_ref::<FPDoubleAttr>()?.clone(),
            ))
        };
        kind.accepts(number(lhs)?.partial_cmp(&number(rhs)?))
    };
    Some(Box::new(integer_attr(ctx, 1, u64::from(result))))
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
    let condition = operands.first()?.as_ref()?.downcast_ref::<IntegerAttr>()?;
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
