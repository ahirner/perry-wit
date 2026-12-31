use crate::{
    emit::{Body, exactly, memory, runtime::Runtime},
    repr::{Repr, repr},
    value::exceptions,
};
use perry_abi::{
    join::Monotone,
    layout::{
        bigint,
        numeric::{Integer, Interval},
    },
};
use perry_mir::{BinaryKind, CompareKind, NumericCastOp, Operator, integer_domain, integer_type};
use perry_wit_diagnostics::{Result, bail_internal, codes, ensure_diag, ensure_internal};
use pliron::{
    builtin::{attributes::IntegerAttr, ops::ConstantOp, types::FP64Type},
    context::{Context, Ptr},
    operation::Operation,
    printable::Printable,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::{LoadOp, NumOp},
};

pub(crate) fn lift_integer(
    body: &mut Body<'_, '_>,
    signed: bool,
    mir: TypeHandle,
    raw: Value,
) -> Result<Value> {
    ensure_diag!(
        mir.deref(body.ctx).is::<perry_mir::BigIntType>(),
        codes::CONTRACT_MISMATCH,
        "WIT 64-bit integers require TypeScript bigint; use Number(value) for an explicit lossy conversion"
    );
    let zero = body.i64_const(0);
    let negative = if signed {
        body.num(NumOpcode::I64LtS, vec![raw, zero])
    } else {
        body.i32_const(0)
    };
    let magnitude = apply_integer_sign(body, raw, negative);
    let size = body.i32_const(bigint::SIZE as i32);
    let value = memory::alloc(body, size);
    body.store(MemKind::I64, value, bigint::MAGNITUDE, magnitude);
    body.store(MemKind::I32, value, bigint::NEGATIVE, negative);
    let extra_len = body.i32_const(0);
    body.store(MemKind::I32, value, bigint::EXTRA_LEN, extra_len);
    Ok(value)
}

pub(crate) mod math;

fn comparison_opcode(kind: CompareKind, integer: Option<Integer>) -> NumOpcode {
    use NumOpcode::*;
    let [lt, le, gt, ge, eq, ne] = match integer.map(|i| (i.bits(), i.signed())) {
        None => [F64Lt, F64Le, F64Gt, F64Ge, F64Eq, F64Ne],
        Some((64, true)) => [I64LtS, I64LeS, I64GtS, I64GeS, I64Eq, I64Ne],
        Some((64, false)) => [I64LtU, I64LeU, I64GtU, I64GeU, I64Eq, I64Ne],
        Some((_, true)) => [I32LtS, I32LeS, I32GtS, I32GeS, I32Eq, I32Ne],
        Some((_, false)) => [I32LtU, I32LeU, I32GtU, I32GeU, I32Eq, I32Ne],
    };
    match kind {
        CompareKind::Lt => lt,
        CompareKind::Le => le,
        CompareKind::Gt => gt,
        CompareKind::Ge => ge,
        CompareKind::Eq => eq,
        CompareKind::Ne => ne,
    }
}

/// Bounds guaranteed by the producing instruction, independent of source-level types.
fn produced_range(ctx: &Context, value: Value) -> Option<Interval> {
    let constant = |value: Value| {
        let op = Operation::get_op::<ConstantOp>(value.defining_op()?, ctx)?;
        let attr = op.get_attr_builtin_constant_value(ctx)?;
        Some(i128::from(
            attr.downcast_ref::<IntegerAttr>()?.value().to_i64(),
        ))
    };
    if let Some(value) = constant(value) {
        return Some(Interval::point(value));
    }
    let op = value.defining_op()?;
    if let Some(load) = Operation::get_op::<LoadOp>(op, ctx) {
        return match *load.get_attr_wasm_load_kind(ctx)? {
            MemKind::I32S8 => Some(Integer::I8.limits()),
            MemKind::I32S16 => Some(Integer::I16.limits()),
            MemKind::I32U8 => Some(Integer::U8.limits()),
            MemKind::I32U16 => Some(Integer::U16.limits()),
            _ => None,
        };
    }
    let num = Operation::get_op::<NumOp>(op, ctx)?;
    match *num.get_attr_wasm_num(ctx)? {
        NumOpcode::I32Extend8S => Some(Integer::I8.limits()),
        NumOpcode::I32Extend16S => Some(Integer::I16.limits()),
        NumOpcode::I32And => op.deref(ctx).operands().find_map(|value| {
            let mask = constant(value)?;
            (mask >= 0).then_some(Interval {
                lower: 0,
                upper: mask,
            })
        }),
        _ => None,
    }
}

/// ToInt32 truncates and wraps modulo 2^32. Within ±2^62 a signed
/// 64-bit truncation cannot saturate. Otherwise subtract whole multiples
/// of 2^32 first. NaN and infinities then truncate to zero.
pub(crate) fn int32_bits(
    body: &mut Body<'_, '_>,
    x: Value,
    target: Integer,
    bounds: Option<Interval>,
) -> Value {
    let x = match bounds {
        Some(range) if range.is_subset_of(target.register().limits()) => {
            let truncate = if target.signed() {
                NumOpcode::I32TruncSatF64S
            } else {
                NumOpcode::I32TruncSatF64U
            };
            return body.num(truncate, vec![x]);
        }
        Some(Interval { lower, upper }) if lower >= -(1 << 62) && upper <= 1 << 62 => x,
        _ => {
            let scale_down = body.f64_const(1.0 / 4_294_967_296.0);
            let scale_up = body.f64_const(4_294_967_296.0);
            let wraps = body.num(NumOpcode::F64Mul, vec![x, scale_down]);
            let wraps = body.num(NumOpcode::F64Trunc, vec![wraps]);
            let wrapped = body.num(NumOpcode::F64Mul, vec![wraps, scale_up]);
            body.num(NumOpcode::F64Sub, vec![x, wrapped])
        }
    };
    let integer = body.num(NumOpcode::I64TruncSatF64S, vec![x]);
    body.num(NumOpcode::I32WrapI64, vec![integer])
}

pub(crate) fn normalize_integer(body: &mut Body<'_, '_>, value: Value, target: Integer) -> Value {
    if target.bits() >= 32 {
        return value;
    }
    if produced_range(body.ctx, value).is_some_and(|range| range.is_subset_of(target.limits())) {
        return value;
    }
    if target.signed() {
        let extend = if target == Integer::I8 {
            NumOpcode::I32Extend8S
        } else {
            NumOpcode::I32Extend16S
        };
        body.num(extend, vec![value])
    } else {
        let mask = body.i32_const(target.limits().upper as i32);
        body.num(NumOpcode::I32And, vec![value, mask])
    }
}

pub(crate) fn integer_payload(body: &mut Body<'_, '_>, value: Value, source: Integer) -> Value {
    if source.bits() == 64 {
        return value;
    }
    let extend = if source.signed() {
        NumOpcode::I64ExtendI32S
    } else {
        NumOpcode::I64ExtendI32U
    };
    body.num(extend, vec![value])
}

fn number_to_integer(
    body: &mut Body<'_, '_>,
    value: Value,
    target: Integer,
    bounds: Option<Interval>,
) -> Value {
    if target.bits() == 64 {
        let truncate = if target.signed() {
            NumOpcode::I64TruncSatF64S
        } else {
            NumOpcode::I64TruncSatF64U
        };
        return body.num(truncate, vec![value]);
    }
    let bits = int32_bits(body, value, target, bounds);
    normalize_integer(body, bits, target)
}

pub(crate) fn cast_operand(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    index: usize,
    target: TypeHandle,
) -> Result<Value> {
    let operand = op.deref(body.ctx).get_operand(index);
    let source = operand.get_type(body.ctx);
    let value = body.mapped(operand)?;
    if source.deref(body.ctx).is::<FP64Type>()
        && let Some(domain) = integer_domain(body.ctx, target)
    {
        let bounds = match Operation::get_op::<NumericCastOp>(op, body.ctx) {
            Some(cast) if cast.get_attr_perry_proven_index(body.ctx).is_some() => {
                Some(perry_mir::byte_lengths())
            }
            _ => body
                .state
                .program_facts
                .integral_interval(body.ctx, operand),
        };
        return Ok(number_to_integer(body, value, domain, bounds));
    }
    numeric_cast(body, value, source, target)
}

pub(crate) fn numeric_cast(
    body: &mut Body<'_, '_>,
    value: Value,
    source: TypeHandle,
    target: TypeHandle,
) -> Result<Value> {
    if source == target {
        return Ok(value);
    }
    if source.deref(body.ctx).is::<perry_mir::BigIntType>() {
        use perry_abi::layout::bigint;
        let magnitude = body.load(MemKind::I64, value, bigint::MAGNITUDE);
        let negative = body.load(MemKind::I32, value, bigint::NEGATIVE);
        let raw = apply_integer_sign(body, magnitude, negative);
        let source = integer_type(body.ctx, Integer::U64).into();
        return numeric_cast(body, raw, source, target);
    }
    match (
        integer_domain(body.ctx, source),
        integer_domain(body.ctx, target),
    ) {
        (Some(from), Some(to)) if to.bits() == 64 => Ok(integer_payload(body, value, from)),
        (Some(from), Some(to)) => {
            if Repr::Integer(to).holds(from) {
                return Ok(value);
            }
            let bits = if from.bits() == 64 {
                body.num(NumOpcode::I32WrapI64, vec![value])
            } else {
                value
            };
            Ok(normalize_integer(body, bits, to))
        }
        (Some(from), None) if target.deref(body.ctx).is::<perry_mir::BigIntType>() => {
            let raw = integer_payload(body, value, from);
            lift_integer(body, from.signed(), target, raw)
        }
        (Some(from), None) if target.deref(body.ctx).is::<FP64Type>() => {
            let convert = match (from.bits() == 64, from.signed()) {
                (false, true) => NumOpcode::F64ConvertI32S,
                (false, false) => NumOpcode::F64ConvertI32U,
                (true, true) => NumOpcode::F64ConvertI64S,
                (true, false) => NumOpcode::F64ConvertI64U,
            };
            Ok(body.num(convert, vec![value]))
        }
        (None, Some(to)) if source.deref(body.ctx).is::<FP64Type>() => {
            Ok(number_to_integer(body, value, to, None))
        }
        _ => bail_internal!(
            "unsupported numeric representation conversion: source={}, target={}",
            source.disp(body.ctx),
            target.disp(body.ctx)
        ),
    }
}

pub(crate) fn binary(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    kind: BinaryKind,
) -> Result<Value> {
    let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
    let operands = body.operands(op)?;
    if ty.deref(body.ctx).is::<perry_mir::BigIntType>() {
        let runtime = match kind {
            BinaryKind::Add => Runtime::StdBigintAdd,
            BinaryKind::Sub => Runtime::StdBigintSub,
            BinaryKind::Mul => Runtime::StdBigintMul,
            BinaryKind::Div => Runtime::StdBigintDiv,
            BinaryKind::Rem => Runtime::StdBigintRem,
            BinaryKind::And => Runtime::StdBigintAnd,
            BinaryKind::Or => Runtime::StdBigintOr,
            BinaryKind::Xor => Runtime::StdBigintXor,
            BinaryKind::Shl => Runtime::StdBigintShl,
            BinaryKind::Shr => Runtime::StdBigintShr,
        };
        let value = body.runtime(runtime, operands);
        let status = body.runtime(Runtime::Status, vec![]);
        exceptions::throw_status_if(body, status, status);
        return Ok(value);
    }
    if let Some(domain) = integer_domain(body.ctx, ty) {
        let opcode = register_opcode(kind.operator(), domain);
        let value = body.num(opcode, operands);
        return Ok(normalize_integer(body, value, domain));
    }
    if !ty.deref(body.ctx).is::<FP64Type>() {
        bail_internal!("{kind:?} requires a resolved numeric representation");
    }
    Ok(match kind {
        BinaryKind::Rem => {
            let divisor =
                crate::repr::nonzero_i32_constant(body.ctx, op.deref(body.ctx).get_operand(1));
            remainder(body, exactly(operands)?, divisor)
        }
        BinaryKind::Add => body.num(NumOpcode::F64Add, operands),
        BinaryKind::Sub => body.num(NumOpcode::F64Sub, operands),
        BinaryKind::Mul => body.num(NumOpcode::F64Mul, operands),
        BinaryKind::Div => body.num(NumOpcode::F64Div, operands),
        _ => bail_internal!("{kind:?} on doubles"),
    })
}

fn remainder(
    body: &mut Body<'_, '_>,
    [dividend, divisor]: [Value; 2],
    constant: Option<i32>,
) -> Value {
    let a = body.num(NumOpcode::I32TruncSatF64S, vec![dividend]);
    let back = body.num(NumOpcode::F64ConvertI32S, vec![a]);
    let mut fast = body.num(NumOpcode::F64Eq, vec![back, dividend]);
    let b = match constant {
        Some(constant) => body.i32_const(constant),
        None => {
            let b = body.num(NumOpcode::I32TruncSatF64S, vec![divisor]);
            let back = body.num(NumOpcode::F64ConvertI32S, vec![b]);
            let exact = body.num(NumOpcode::F64Eq, vec![back, divisor]);
            fast = body.num(NumOpcode::I32And, vec![fast, exact]);
            // A zero divisor gives NaN (`fmod`); `i32.rem_s` would trap.
            let zero = body.num(NumOpcode::I32Eqz, vec![b]);
            let nonzero = body.num(NumOpcode::I32Eqz, vec![zero]);
            fast = body.num(NumOpcode::I32And, vec![fast, nonzero]);
            b
        }
    };
    let f64 = FP64Type::get(body.ctx).into();

    let general = body.enter_if(fast);
    let join = body.new_block(vec![f64]);
    let rem = body.num(NumOpcode::I32RemS, vec![a, b]);
    let rem = body.num(NumOpcode::F64ConvertI32S, vec![rem]);
    let rem = body.num(NumOpcode::F64Copysign, vec![rem, dividend]);
    body.br(join, vec![rem]);
    body.block = general;
    let rem = body.runtime(Runtime::F64Rem, vec![dividend, divisor]);
    body.join_value(join, rem)
}

pub(crate) fn host_parameters(body: &mut Body<'_, '_>) -> Vec<Value> {
    body.parameters()
        .into_iter()
        .map(|value| {
            if value.get_type(body.ctx).deref(body.ctx).is::<FP64Type>() {
                host_number(body, value)
            } else {
                value
            }
        })
        .collect()
}

pub(crate) fn host_number(body: &mut Body<'_, '_>, number: Value) -> Value {
    if !body.state.record_layouts.marks_numbers {
        return number;
    }
    let one = body.f64_const(1.0);
    body.num(NumOpcode::F64Mul, vec![number, one])
}

/// Compare two scalars of MIR type `ty`: floats and integers by value, references (and
/// optional references) by address, which only answers identity.
pub(crate) fn scalar_comparison(
    body: &mut Body<'_, '_>,
    kind: CompareKind,
    ty: TypeHandle,
    left: Value,
    right: Value,
) -> Result<Value> {
    let scalar = perry_mir::present_type(body.ctx, ty);
    let integer = if left.get_type(body.ctx).deref(body.ctx).is::<FP64Type>() {
        None
    } else if let Some(domain) = integer_domain(body.ctx, scalar) {
        Some(domain)
    } else {
        ensure_internal!(
            matches!(repr(body.ctx, scalar)?, Repr::Ref | Repr::Bool) && kind.is_equality(),
            "comparison {kind:?} is not supported on {}",
            ty.disp(body.ctx)
        );
        Some(Integer::U32)
    };
    Ok(body.num(comparison_opcode(kind, integer), vec![left, right]))
}

pub(crate) fn compare_orders(
    body: &mut Body<'_, '_>,
    kind: CompareKind,
    orders: [Value; 2],
) -> Value {
    let opcode = comparison_opcode(kind, Some(Integer::I32));
    body.num(opcode, orders.to_vec())
}

pub(crate) fn apply_integer_sign(body: &mut Body<'_, '_>, value: Value, negative: Value) -> Value {
    let wide = integer_domain(body.ctx, value.get_type(body.ctx))
        .is_some_and(|domain| domain.bits() == 64);
    let opcode = if wide {
        NumOpcode::I64Sub
    } else {
        NumOpcode::I32Sub
    };
    let zero = body.zero(value.get_type(body.ctx));
    let inverted = body.num(opcode, vec![zero, value]);
    body.select(negative, inverted, value)
}

pub(crate) fn register_opcode(operator: Operator, register: Integer) -> NumOpcode {
    let (narrow, wide) = match (operator, register.signed()) {
        (Operator::Add, _) => (NumOpcode::I32Add, NumOpcode::I64Add),
        (Operator::Sub, _) => (NumOpcode::I32Sub, NumOpcode::I64Sub),
        (Operator::Mul, _) => (NumOpcode::I32Mul, NumOpcode::I64Mul),
        (Operator::Div, true) => (NumOpcode::I32DivS, NumOpcode::I64DivS),
        (Operator::Div, false) => (NumOpcode::I32DivU, NumOpcode::I64DivU),
        (Operator::Rem, true) => (NumOpcode::I32RemS, NumOpcode::I64RemS),
        (Operator::Rem, false) => (NumOpcode::I32RemU, NumOpcode::I64RemU),
        (Operator::And, _) => (NumOpcode::I32And, NumOpcode::I64And),
        (Operator::Or, _) => (NumOpcode::I32Or, NumOpcode::I64Or),
        (Operator::Xor, _) => (NumOpcode::I32Xor, NumOpcode::I64Xor),
        (Operator::Shl, _) => (NumOpcode::I32Shl, NumOpcode::I64Shl),
        (Operator::Shr, true) => (NumOpcode::I32ShrS, NumOpcode::I64ShrS),
        (Operator::Shr, false) => (NumOpcode::I32ShrU, NumOpcode::I64ShrU),
    };
    if register.bits() == 64 { wide } else { narrow }
}
