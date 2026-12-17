//! Numeric domains and range operations used by the compositional solver.
use super::{Fact, Integer, Interval, Presence, Range, Solver, State};
use crate::{
    attrs::{BinaryKind, Integral, NumericConstant},
    integers::BigIntConstOp,
    join::Monotone,
};
use pliron::{
    builtin::{
        attributes::IntegerAttr,
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    utils::apint::{APInt, bw},
    value::Value,
};

impl Presence {
    pub(super) fn declared(ctx: &Context, ty: TypeHandle) -> Self {
        let (inner, absent) = crate::optional_parts(ctx, ty)
            .map_or((ty, None), |(inner, states)| (inner, Some(states)));
        Self {
            present: !inner.deref(ctx).is::<crate::NeverType>(),
            absent,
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
        let integer = crate::typed::<IntegerType>(ctx, ty)?;
        if integer.deref(ctx).signedness() == Signedness::Signless {
            return None;
        }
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

pub(super) fn const_parsed_int(ctx: &Context, op: Ptr<Operation>) -> Option<NumericConstant> {
    use perry_abi::number::{Number, parse_integer};
    if crate::intrinsics::intrinsic_of(ctx, op) != Some(crate::intrinsics::Intrinsic::ParseInt) {
        return None;
    }
    let operation = op.deref(ctx);
    let string = operation.get_operand(0).defining_op()?;
    let string = Operation::get_op::<crate::collections::StringConstOp>(string, ctx)?;
    let text = string.get_attr_perry_string_value(ctx)?;
    let radix = constant(ctx, operation.get_operand(1).defining_op()?)?;
    Some(match parse_integer(text.as_ref(), radix.number()) {
        Number::Signed(value) => NumericConstant::Signed(value),
        Number::Unsigned(value) => NumericConstant::Unsigned(value),
        Number::Float(value) => NumericConstant::Float(value.to_bits()),
    })
}

pub(super) fn integral(ctx: &Context, op: Ptr<Operation>) -> Option<Integral> {
    if let Some(parsed) = const_parsed_int(ctx, op) {
        return parsed.integer().map(Integral::Literal);
    }
    if let Some(constant) = Operation::get_op::<BigIntConstOp>(op, ctx) {
        return Some(Integral::Literal(constant.magnitude(ctx)? as i128));
    }
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    let number = NumericConstant::of(ctx, &**attr)?;
    if attr.is::<IntegerAttr>() {
        number.integer().map(Integral::Bound)
    } else {
        number.integral()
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
    domain: Option<Integer>,
) -> Range {
    let (a, b) = match (lhs, rhs) {
        (Range::Bottom, _) | (_, Range::Bottom) => return Range::Bottom,
        (Range::Bounds(a), Range::Bounds(b)) => (a, b),
        _ => return Range::of(domain),
    };
    let b = if kind == BinaryKind::Sub {
        Interval {
            lower: negate_end(b.upper),
            upper: negate_end(b.lower),
        }
    } else {
        b
    };
    let interval = match kind {
        BinaryKind::Add | BinaryKind::Sub
            if domain.is_none()
                && ((a.lower == i128::MIN && b.upper == i128::MAX)
                    || (a.upper == i128::MAX && b.lower == i128::MIN)) =>
        {
            // Opposite infinities can produce NaN, which branch comparisons cannot bound.
            return Range::Unknown;
        }
        BinaryKind::Add | BinaryKind::Sub => Interval {
            lower: add_end(a.lower, b.lower, i128::MIN),
            upper: add_end(a.upper, b.upper, i128::MAX),
        },
        _ if domain.is_none()
            && [a.lower, a.upper, b.lower, b.upper]
                .iter()
                .any(|&bound| bound == i128::MIN || bound == i128::MAX) =>
        {
            return Range::Unknown;
        }
        BinaryKind::Mul => {
            let [Some(ll), Some(lu), Some(ul), Some(uu)] = [
                a.lower.checked_mul(b.lower),
                a.lower.checked_mul(b.upper),
                a.upper.checked_mul(b.lower),
                a.upper.checked_mul(b.upper),
            ] else {
                return Range::of(domain);
            };
            Interval {
                lower: ll.min(lu).min(ul).min(uu),
                upper: ll.max(lu).max(ul).max(uu),
            }
        }
        _ => return Range::Unknown,
    };
    Range::clamp(interval, domain)
}

/// The sum of two interval ends. Without a domain, `unbounded` (`i128::MIN` for lower ends,
/// `i128::MAX` for upper ends) stands for no bound and absorbs any addend.
fn add_end(a: i128, b: i128, unbounded: i128) -> i128 {
    if a == unbounded || b == unbounded {
        unbounded
    } else {
        a.saturating_add(b)
    }
}

/// The negation of an interval end, mapping each unbounded end to the opposite one.
fn negate_end(end: i128) -> i128 {
    match end {
        i128::MIN => i128::MAX,
        i128::MAX => i128::MIN,
        end => -end,
    }
}

/// The kind of `op` when it is integer-domain arithmetic: `+`, `-`, `*`, or BigInt `/` and `%`.
pub(super) fn integer_arithmetic(ctx: &Context, op: Ptr<Operation>) -> Option<BinaryKind> {
    let kind = Operation::get_op::<crate::scalar::BinaryOp>(op, ctx)?.kind(ctx);
    let bigint = || {
        op.deref(ctx)
            .get_result(0)
            .get_type(ctx)
            .deref(ctx)
            .is::<crate::types::BigIntType>()
    };
    (matches!(kind, BinaryKind::Add | BinaryKind::Sub | BinaryKind::Mul) || bigint())
        .then_some(kind)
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

/// The value of a `builtin.constant` op.
pub(crate) fn constant(ctx: &Context, op: Ptr<Operation>) -> Option<NumericConstant> {
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    NumericConstant::of(ctx, &**attr)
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
        let (mut has_numeric, mut has_original, mut has_64bit, mut all_literal, mut negative) =
            (false, false, false, true, false);
        let mut common_int: Option<Integer> = None;
        for v in inputs {
            let fact = state.fact(v);
            negative |= !matches!(state.range(v), Range::Bounds(i) if i.lower >= 0);
            match fact {
                Fact::Bottom => return Fact::Bottom,
                Fact::Numeric => {
                    has_numeric = true;
                    all_literal = false;
                }
                Fact::Original => {
                    has_original = true;
                    all_literal = false;
                }
                Fact::Integer(int) => {
                    has_64bit |= int.bits() == 64;
                    all_literal = false;
                    common_int = common_int.join(Some(int));
                }
                Fact::Literal => {}
            }
        }
        let specialize = self.analysis.keys[id].specialize;
        if specialize && (has_numeric || (has_original && has_64bit)) {
            return Fact::Numeric;
        }
        if has_original {
            return Fact::Original;
        }
        if !specialize {
            return if all_literal {
                Fact::Literal
            } else {
                Fact::Original
            };
        }
        if common_int.is_some() && negative && state.is_constrained(result) {
            common_int = common_int.join(Some(Integer::I32));
        }
        common_int
            .join(state.width(result))
            .map_or(Fact::Literal, Fact::Integer)
    }
}
