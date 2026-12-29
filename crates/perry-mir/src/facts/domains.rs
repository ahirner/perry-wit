//! Numeric domains and range operations used by the compositional solver.
use super::{Fact, Integer, Interval, Precision, Presence, Range, Solver, State};
use crate::{
    attrs::{BinaryKind, Integral},
    integers::BigIntConstOp,
    join::Monotone,
    types::BigIntType,
};
use pliron::{
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        ops::ConstantOp,
        types::{FP64Type, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    operation::Operation,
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
        let carrier = crate::optional::Carrier::of(ctx, ty);
        Self {
            present: !carrier.present.deref(ctx).is::<crate::NeverType>(),
            absent: carrier.absent,
        }
    }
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

pub(super) fn const_parsed_int(ctx: &Context, op: Ptr<Operation>) -> Option<f64> {
    use perry_abi::number::parse_integer;
    if crate::intrinsics::intrinsic_of(ctx, op) != Some(crate::intrinsics::Intrinsic::ParseInt) {
        return None;
    }
    let operation = op.deref(ctx);
    let string = operation.get_operand(0).defining_op()?;
    let string = Operation::get_op::<crate::collections::StringConstOp>(string, ctx)?;
    let text = string.get_attr_perry_string_value(ctx)?;
    let radix = number_literal(ctx, operation.get_operand(1).defining_op()?)?;
    Some(parse_integer(text.as_ref(), radix))
}

pub(super) fn integral(ctx: &Context, op: Ptr<Operation>) -> Option<Integral> {
    if let Some(parsed) = const_parsed_int(ctx, op) {
        return Integral::of_number(parsed);
    }
    if let Some(constant) = Operation::get_op::<BigIntConstOp>(op, ctx) {
        return Some(Integral::Literal(constant.magnitude(ctx)? as i128));
    }
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    match Integral::of(ctx, &**attr)? {
        Integral::Literal(value) if attr.is::<IntegerAttr>() => Some(Integral::Bound(value)),
        integral => Some(integral),
    }
}

impl Integral {
    pub(super) fn interval(self) -> Interval {
        let (Self::Literal(value) | Self::Bound(value)) = self;
        Interval::point(value)
    }
}

pub(super) fn arithmetic_range(
    kind: BinaryKind,
    lhs: Range,
    rhs: Range,
    precision: Precision,
) -> Range {
    let operator = kind.operator();
    if operator.yields_integers(precision) {
        lhs.combine(operator, rhs, precision)
    } else if lhs == Range::Bottom || rhs == Range::Bottom {
        Range::Bottom
    } else {
        Range::Unknown
    }
}

pub(super) fn precision(ctx: &Context, result: Value) -> Precision {
    if result.get_type(ctx).deref(ctx).is::<FP64Type>() {
        Precision::Double
    } else {
        Precision::Exact
    }
}

pub(super) fn comparison_domain(
    ctx: &Context,
    state: &State,
    inputs: &[Value; 2],
) -> Option<Integer> {
    let [a, b] = *inputs;
    let optional = crate::optional::absence(ctx, a.get_type(ctx)).is_some()
        || crate::optional::absence(ctx, b.get_type(ctx)).is_some();
    state.value(a).comparison(state.value(b), optional)
}

pub(crate) fn literal(ctx: &Context, op: Ptr<Operation>) -> Option<u64> {
    match integral(ctx, op)? {
        Integral::Literal(value) => Some(value as u64),
        Integral::Bound(_) => None,
    }
}

pub(crate) fn number_literal(ctx: &Context, op: Ptr<Operation>) -> Option<f64> {
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    Some(f64::from(attr.downcast_ref::<FPDoubleAttr>()?.clone()))
}

impl Solver {
    pub(super) fn arithmetic(
        &self,
        ctx: &Context,
        id: usize,
        inputs: impl Iterator<Item = Value>,
        result: Value,
    ) -> Fact {
        if let Some(integer) = Integer::from_type(ctx, result.get_type(ctx)) {
            return Fact::Integer(integer);
        }
        let state = &self.analysis.states[id];
        if state.preserves_original(result) {
            return Fact::Original;
        }
        let bigint = result.get_type(ctx).deref(ctx).is::<BigIntType>();
        let (mut has_original, mut negative) = (false, false);
        let mut common_int: Option<Integer> = None;
        for v in inputs {
            let fact = state.fact(v);
            negative |= !matches!(state.range(v), Range::Bounds(i) if i.lower >= 0);
            match fact {
                Fact::Bottom => return Fact::Bottom,
                Fact::Original => has_original = true,
                Fact::Integer(int) => common_int = common_int.join(Some(int)),
                Fact::Literal => {}
            }
        }
        if has_original && !(bigint && self.analysis.keys[id].specialize) {
            return Fact::Original;
        }
        if !self.analysis.keys[id].specialize {
            return if common_int.is_none() {
                Fact::Literal
            } else {
                Fact::Original
            };
        }
        if common_int.is_some() && negative && !bigint && state.is_constrained(result) {
            common_int = common_int.join(Some(Integer::I32));
        }
        common_int
            .join(state.width(result))
            .or(bigint.then_some(Integer::I64))
            .map_or(Fact::Literal, Fact::Integer)
    }
}
