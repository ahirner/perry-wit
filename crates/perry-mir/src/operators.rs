//! One operation per source operator. Lowering emits them, and [Expand] replaces them by the
//! operations that the optimizer and code generation know.
use crate::{
    attrs::{BinaryKind, CompareKind},
    collections::{ConcatOp, StringLenOp},
    constants::integer_constant,
    integers::BigIntConstOp,
    intrinsics::{Intrinsic, IntrinsicOp},
    scalar::{BinaryOp, CompareOp},
    signatures::Ty,
};
use pliron::{
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::OneResultInterface,
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    common_traits::Verify,
    context::{Context, Ptr},
    irbuild::{
        inserter::Inserter,
        match_rewrite::{MatchRewrite, MatchRewriter},
        rewriter::Rewriter,
    },
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    utils::apint::{APInt, bw},
    value::Value,
};
use pliron_control::{op_schema, schema::ResultType};

op_schema! {
    /// ECMAScript `ToBoolean` of a present value.
    pub TruthyOp(value) -> infallible;
    name = "perry.truthy";
    constructors { pub new(value: Value) => infer(); }
    result(ctx): Ty = Ty::Predicate;
}

op_schema! {
    /// ECMAScript `!` of a condition.
    pub NotOp(condition) -> infallible;
    name = "perry.not";
    constructors { pub new(condition: Value) => infer(); }
    result(ctx): Ty = Ty::Predicate;
}

op_schema! {
    /// ECMAScript unary `-` of a number or `bigint`.
    pub NegateOp(value) -> infallible;
    name = "perry.negate";
    constructors { pub new(value: Value) => infer(value); }
    result(ctx, value: Value): TypeHandle = value.get_type(ctx);
}

fn joins_text(ctx: &Context, op: Ptr<Operation>) -> bool {
    Operation::get_op::<BinaryOp>(op, ctx)
        .is_some_and(|binary| Ty::String.matches(ctx, binary.get_result(ctx).get_type(ctx)))
}

pub(crate) struct Expand;

impl MatchRewrite for Expand {
    fn r#match(&mut self, ctx: &Context, op: Ptr<Operation>) -> bool {
        crate::is_any::<(TruthyOp, NotOp, NegateOp)>(ctx, op) || joins_text(ctx, op)
    }

    fn rewrite(
        &mut self,
        ctx: &mut Context,
        rewriter: &mut MatchRewriter,
        op: Ptr<Operation>,
    ) -> Result<()> {
        let value = op.deref(ctx).get_operand(0);
        let expanded = if Operation::is_op::<TruthyOp>(op, ctx) {
            truthy(ctx, rewriter, value)
        } else if Operation::is_op::<NotOp>(op, ctx) {
            let no = zero(ctx, rewriter, 1);
            CompareOp::new(ctx, CompareKind::Eq, value, no).get_operation()
        } else if Operation::is_op::<NegateOp>(op, ctx) {
            negate(ctx, rewriter, value).get_operation()
        } else {
            let right = op.deref(ctx).get_operand(1);
            ConcatOp::new(ctx, value, right).get_operation()
        };
        rewriter.insert_operation(ctx, expanded);
        rewriter.replace_operation(ctx, op, expanded);
        Ok(())
    }
}

fn emit(ctx: &mut Context, rewriter: &mut MatchRewriter, op: impl Op) -> Value {
    rewriter.insert_op(ctx, &op);
    op.get_operation().deref(ctx).get_result(0)
}

fn zero(ctx: &mut Context, rewriter: &mut MatchRewriter, width: u32) -> Value {
    let zero = integer_constant(ctx, width, 0);
    emit(ctx, rewriter, zero)
}

fn truthy(ctx: &mut Context, rewriter: &mut MatchRewriter, value: Value) -> Ptr<Operation> {
    let ty = value.get_type(ctx);
    if Ty::Number.matches(ctx, ty) {
        let absolute = IntrinsicOp::new(ctx, Intrinsic::MathAbs, vec![value]);
        let absolute = emit(ctx, rewriter, absolute);
        let zero = ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(0.0)));
        let zero = emit(ctx, rewriter, zero);
        return CompareOp::new(ctx, CompareKind::Gt, absolute, zero).get_operation();
    }
    if Ty::String.matches(ctx, ty) {
        let length = StringLenOp::new(ctx, value);
        let length = emit(ctx, rewriter, length);
        let zero = zero(ctx, rewriter, 32);
        return CompareOp::new(ctx, CompareKind::Ne, length, zero).get_operation();
    }
    IntrinsicOp::new(ctx, Intrinsic::JsonTruthy, vec![value]).get_operation()
}

fn negate(ctx: &mut Context, rewriter: &mut MatchRewriter, value: Value) -> BinaryOp {
    if Ty::BigInt.matches(ctx, value.get_type(ctx)) {
        let word = IntegerType::get(ctx, u64::BITS, Signedness::Unsigned);
        let zero = BigIntConstOp::new(ctx, IntegerAttr::new(word, APInt::from_u64(0, bw(64))));
        let zero = emit(ctx, rewriter, zero);
        return BinaryOp::new(ctx, BinaryKind::Sub, zero, value);
    }
    // Multiplication preserves the sign of a negated zero.
    let minus_one = ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(-1.0)));
    let minus_one = emit(ctx, rewriter, minus_one);
    BinaryOp::new(ctx, BinaryKind::Mul, minus_one, value)
}
