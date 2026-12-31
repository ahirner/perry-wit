use crate::{
    emit::{Body, builder::exactly, memory, runtime::Runtime},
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
    ctx: &mut Context,
    signed: bool,
    mir: TypeHandle,
    raw: Value,
) -> Result<Value> {
    ensure_diag!(
        mir.deref(ctx).is::<perry_mir::BigIntType>(),
        codes::CONTRACT_MISMATCH,
        "WIT 64-bit integers require TypeScript bigint; use Number(value) for an explicit lossy conversion"
    );
    let zero = body.cursor.i64_const(ctx, 0);
    let negative = if signed {
        body.cursor.num(ctx, NumOpcode::I64LtS, vec![raw, zero])
    } else {
        body.cursor.i32_const(ctx, 0)
    };
    let magnitude = apply_integer_sign(body, ctx, raw, negative);
    let size = body.cursor.i32_const(ctx, bigint::SIZE as i32);
    let value = memory::alloc(body, ctx, size);
    body.cursor
        .store(ctx, MemKind::I64, value, bigint::MAGNITUDE, magnitude);
    body.cursor
        .store(ctx, MemKind::I32, value, bigint::NEGATIVE, negative);
    let extra_len = body.cursor.i32_const(ctx, 0);
    body.cursor
        .store(ctx, MemKind::I32, value, bigint::EXTRA_LEN, extra_len);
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
    ctx: &mut Context,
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
            return body.cursor.num(ctx, truncate, vec![x]);
        }
        Some(Interval { lower, upper }) if lower >= -(1 << 62) && upper <= 1 << 62 => x,
        _ => {
            let scale_down = body.cursor.f64_const(ctx, 1.0 / 4_294_967_296.0);
            let scale_up = body.cursor.f64_const(ctx, 4_294_967_296.0);
            let wraps = body.cursor.num(ctx, NumOpcode::F64Mul, vec![x, scale_down]);
            let wraps = body.cursor.num(ctx, NumOpcode::F64Trunc, vec![wraps]);
            let wrapped = body
                .cursor
                .num(ctx, NumOpcode::F64Mul, vec![wraps, scale_up]);
            body.cursor.num(ctx, NumOpcode::F64Sub, vec![x, wrapped])
        }
    };
    let integer = body.cursor.num(ctx, NumOpcode::I64TruncSatF64S, vec![x]);
    body.cursor.num(ctx, NumOpcode::I32WrapI64, vec![integer])
}

pub(crate) fn normalize_integer(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    target: Integer,
) -> Value {
    if target.bits() >= 32 {
        return value;
    }
    if produced_range(ctx, value).is_some_and(|range| range.is_subset_of(target.limits())) {
        return value;
    }
    if target.signed() {
        let extend = if target == Integer::I8 {
            NumOpcode::I32Extend8S
        } else {
            NumOpcode::I32Extend16S
        };
        body.cursor.num(ctx, extend, vec![value])
    } else {
        let mask = body.cursor.i32_const(ctx, target.limits().upper as i32);
        body.cursor.num(ctx, NumOpcode::I32And, vec![value, mask])
    }
}

pub(crate) fn integer_payload(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    source: Integer,
) -> Value {
    if source.bits() == 64 {
        return value;
    }
    let extend = if source.signed() {
        NumOpcode::I64ExtendI32S
    } else {
        NumOpcode::I64ExtendI32U
    };
    body.cursor.num(ctx, extend, vec![value])
}

fn number_to_integer(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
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
        return body.cursor.num(ctx, truncate, vec![value]);
    }
    let bits = int32_bits(body, ctx, value, target, bounds);
    normalize_integer(body, ctx, bits, target)
}

pub(crate) fn cast_operand(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    index: usize,
    target: TypeHandle,
) -> Result<Value> {
    let operand = op.deref(ctx).get_operand(index);
    let source = operand.get_type(ctx);
    let value = body.mapped(ctx, operand)?;
    if source.deref(ctx).is::<FP64Type>()
        && let Some(domain) = integer_domain(ctx, target)
    {
        let bounds = match Operation::get_op::<NumericCastOp>(op, ctx) {
            Some(cast) if cast.get_attr_perry_proven_index(ctx).is_some() => {
                Some(perry_mir::byte_lengths())
            }
            _ => body.state.program_facts.integral_interval(ctx, operand),
        };
        return Ok(number_to_integer(body, ctx, value, domain, bounds));
    }
    numeric_cast(body, ctx, value, source, target)
}

pub(crate) fn numeric_cast(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    source: TypeHandle,
    target: TypeHandle,
) -> Result<Value> {
    if source == target {
        return Ok(value);
    }
    if source.deref(ctx).is::<perry_mir::BigIntType>() {
        use perry_abi::layout::bigint;
        let magnitude = body
            .cursor
            .load(ctx, MemKind::I64, value, bigint::MAGNITUDE);
        let negative = body.cursor.load(ctx, MemKind::I32, value, bigint::NEGATIVE);
        let raw = apply_integer_sign(body, ctx, magnitude, negative);
        let source = integer_type(ctx, Integer::U64).into();
        return numeric_cast(body, ctx, raw, source, target);
    }
    match (integer_domain(ctx, source), integer_domain(ctx, target)) {
        (Some(from), Some(to)) if to.bits() == 64 => Ok(integer_payload(body, ctx, value, from)),
        (Some(from), Some(to)) => {
            if Repr::Integer(to).holds(from) {
                return Ok(value);
            }
            let bits = if from.bits() == 64 {
                body.cursor.num(ctx, NumOpcode::I32WrapI64, vec![value])
            } else {
                value
            };
            Ok(normalize_integer(body, ctx, bits, to))
        }
        (Some(from), None) if target.deref(ctx).is::<perry_mir::BigIntType>() => {
            let raw = integer_payload(body, ctx, value, from);
            lift_integer(body, ctx, from.signed(), target, raw)
        }
        (Some(from), None) if target.deref(ctx).is::<FP64Type>() => {
            let convert = match (from.bits() == 64, from.signed()) {
                (false, true) => NumOpcode::F64ConvertI32S,
                (false, false) => NumOpcode::F64ConvertI32U,
                (true, true) => NumOpcode::F64ConvertI64S,
                (true, false) => NumOpcode::F64ConvertI64U,
            };
            Ok(body.cursor.num(ctx, convert, vec![value]))
        }
        (None, Some(to)) if source.deref(ctx).is::<FP64Type>() => {
            Ok(number_to_integer(body, ctx, value, to, None))
        }
        _ => bail_internal!(
            "unsupported numeric representation conversion: source={}, target={}",
            source.disp(ctx),
            target.disp(ctx)
        ),
    }
}

pub(crate) fn binary(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    kind: BinaryKind,
) -> Result<Value> {
    let ty = op.deref(ctx).get_result(0).get_type(ctx);
    let operands = body.operands(ctx, op)?;
    if ty.deref(ctx).is::<perry_mir::BigIntType>() {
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
        let value = body.runtime(ctx, runtime, operands);
        let status = body.runtime(ctx, Runtime::Status, vec![]);
        exceptions::throw_status_if(body, ctx, status, status);
        return Ok(value);
    }
    if let Some(domain) = integer_domain(ctx, ty) {
        let opcode = register_opcode(kind.operator(), domain);
        let value = body.cursor.num(ctx, opcode, operands);
        return Ok(normalize_integer(body, ctx, value, domain));
    }
    if !ty.deref(ctx).is::<FP64Type>() {
        bail_internal!("{kind:?} requires a resolved numeric representation");
    }
    Ok(match kind {
        BinaryKind::Rem => {
            let divisor = crate::repr::nonzero_i32_constant(ctx, op.deref(ctx).get_operand(1));
            remainder(body, ctx, exactly(operands)?, divisor)
        }
        BinaryKind::Add => body.cursor.num(ctx, NumOpcode::F64Add, operands),
        BinaryKind::Sub => body.cursor.num(ctx, NumOpcode::F64Sub, operands),
        BinaryKind::Mul => body.cursor.num(ctx, NumOpcode::F64Mul, operands),
        BinaryKind::Div => body.cursor.num(ctx, NumOpcode::F64Div, operands),
        _ => bail_internal!("{kind:?} on doubles"),
    })
}

fn remainder(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    [dividend, divisor]: [Value; 2],
    constant: Option<i32>,
) -> Value {
    let a = body
        .cursor
        .num(ctx, NumOpcode::I32TruncSatF64S, vec![dividend]);
    let back = body.cursor.num(ctx, NumOpcode::F64ConvertI32S, vec![a]);
    let mut fast = body.cursor.num(ctx, NumOpcode::F64Eq, vec![back, dividend]);
    let b = match constant {
        Some(constant) => body.cursor.i32_const(ctx, constant),
        None => {
            let b = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64S, vec![divisor]);
            let back = body.cursor.num(ctx, NumOpcode::F64ConvertI32S, vec![b]);
            let exact = body.cursor.num(ctx, NumOpcode::F64Eq, vec![back, divisor]);
            fast = body.cursor.num(ctx, NumOpcode::I32And, vec![fast, exact]);
            // A zero divisor gives NaN (`fmod`); `i32.rem_s` would trap.
            let zero = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![b]);
            let nonzero = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![zero]);
            fast = body.cursor.num(ctx, NumOpcode::I32And, vec![fast, nonzero]);
            b
        }
    };
    let f64 = FP64Type::get(ctx).into();

    let general = body.cursor.enter_if(ctx, fast);
    let join = body.cursor.new_block(ctx, vec![f64]);
    let rem = body.cursor.num(ctx, NumOpcode::I32RemS, vec![a, b]);
    let rem = body.cursor.num(ctx, NumOpcode::F64ConvertI32S, vec![rem]);
    let rem = body
        .cursor
        .num(ctx, NumOpcode::F64Copysign, vec![rem, dividend]);
    body.cursor.br(ctx, join, vec![rem]);
    body.cursor.block = general;
    let rem = body.runtime(ctx, Runtime::F64Rem, vec![dividend, divisor]);
    body.cursor.join_value(ctx, join, rem)
}

pub(crate) fn host_parameters(body: &mut Body<'_, '_>, ctx: &mut Context) -> Vec<Value> {
    body.parameters(ctx)
        .into_iter()
        .map(|value| {
            if value.get_type(ctx).deref(ctx).is::<FP64Type>() {
                host_number(body, ctx, value)
            } else {
                value
            }
        })
        .collect()
}

pub(crate) fn host_number(body: &mut Body<'_, '_>, ctx: &mut Context, number: Value) -> Value {
    if !body.state.record_layouts.marks_numbers {
        return number;
    }
    let one = body.cursor.f64_const(ctx, 1.0);
    body.cursor.num(ctx, NumOpcode::F64Mul, vec![number, one])
}

/// Compare two scalars of MIR type `ty`: floats and integers by value, references (and
/// optional references) by address, which only answers identity.
pub(crate) fn scalar_comparison(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    kind: CompareKind,
    ty: TypeHandle,
    left: Value,
    right: Value,
) -> Result<Value> {
    let scalar = perry_mir::present_type(ctx, ty);
    let integer = if left.get_type(ctx).deref(ctx).is::<FP64Type>() {
        None
    } else if let Some(domain) = integer_domain(ctx, scalar) {
        Some(domain)
    } else {
        ensure_internal!(
            matches!(repr(ctx, scalar)?, Repr::Ref | Repr::Bool) && kind.is_equality(),
            "comparison {kind:?} is not supported on {}",
            ty.disp(ctx)
        );
        Some(Integer::U32)
    };
    Ok(body
        .cursor
        .num(ctx, comparison_opcode(kind, integer), vec![left, right]))
}

pub(crate) fn compare_orders(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    kind: CompareKind,
    orders: [Value; 2],
) -> Value {
    let opcode = comparison_opcode(kind, Some(Integer::I32));
    body.cursor.num(ctx, opcode, orders.to_vec())
}

pub(crate) fn apply_integer_sign(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    negative: Value,
) -> Value {
    let wide = integer_domain(ctx, value.get_type(ctx)).is_some_and(|domain| domain.bits() == 64);
    let opcode = if wide {
        NumOpcode::I64Sub
    } else {
        NumOpcode::I32Sub
    };
    let zero = body.cursor.zero(ctx, value.get_type(ctx));
    let inverted = body.cursor.num(ctx, opcode, vec![zero, value]);
    body.cursor.select(ctx, negative, inverted, value)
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
