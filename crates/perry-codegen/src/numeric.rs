//! Lower numeric conversions, semantic widths and lossless tagged alternatives.
pub(crate) mod math;

use crate::builder::Cursor;
use crate::{
    body::Body,
    repr::{Carriers, Repr, repr},
    runtime::Runtime,
    values::is_numeric_type,
};
use perry_abi::join::Monotone;
use perry_abi::layout::numeric::{FLOAT, Integer, Interval};
use perry_mir::{
    BinaryKind, CompareKind, NumericCastOp, NumericType, integer_domain, integer_type,
};
use perry_wit_diagnostics::{Result, bail_internal, ensure_internal};
use pliron::{
    builtin::{attributes::IntegerAttr, ops::ConstantOp, types::FP64Type},
    context::{Context, Ptr},
    operation::Operation,
    printable::Printable,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};
use pliron_wasm::ops::{LoadOp, NumOp};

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
    cursor: &mut Cursor,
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
            return cursor.num(ctx, truncate, vec![x]);
        }
        Some(Interval { lower, upper }) if lower >= -(1 << 62) && upper <= 1 << 62 => x,
        _ => {
            let scale_down = cursor.f64_const(ctx, 1.0 / 4_294_967_296.0);
            let scale_up = cursor.f64_const(ctx, 4_294_967_296.0);
            let wraps = cursor.num(ctx, NumOpcode::F64Mul, vec![x, scale_down]);
            let wraps = cursor.num(ctx, NumOpcode::F64Trunc, vec![wraps]);
            let wrapped = cursor.num(ctx, NumOpcode::F64Mul, vec![wraps, scale_up]);
            cursor.num(ctx, NumOpcode::F64Sub, vec![x, wrapped])
        }
    };
    let integer = cursor.num(ctx, NumOpcode::I64TruncSatF64S, vec![x]);
    cursor.num(ctx, NumOpcode::I32WrapI64, vec![integer])
}

pub(crate) fn normalize_integer(
    cursor: &mut Cursor,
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
        cursor.num(ctx, extend, vec![value])
    } else {
        let mask = cursor.i32_const(ctx, target.limits().upper as i32);
        cursor.num(ctx, NumOpcode::I32And, vec![value, mask])
    }
}

pub(crate) fn integer_payload(
    cursor: &mut Cursor,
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
    cursor.num(ctx, extend, vec![value])
}

fn number_to_integer(
    cursor: &mut Cursor,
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
        return cursor.num(ctx, truncate, vec![value]);
    }
    let bits = int32_bits(cursor, ctx, value, target, bounds);
    normalize_integer(cursor, ctx, bits, target)
}

pub(crate) fn cast_operand(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    index: usize,
    target: TypeHandle,
) -> Result<Carriers<Value>> {
    let operand = op.deref(ctx).get_operand(index);
    let source = operand.get_type(ctx);
    let value = body.mapped_value(ctx, operand)?;
    if source.deref(ctx).is::<FP64Type>()
        && let Some(domain) = integer_domain(ctx, target)
    {
        let bounds = match Operation::get_op::<NumericCastOp>(op, ctx) {
            Some(cast) if cast.get_attr_perry_proven_index(ctx).is_some() => {
                Some(Integer::U32.limits())
            }
            _ => body.state.program_facts.integral_interval(ctx, operand),
        };
        return Ok(Carriers::Scalar(number_to_integer(
            &mut body.cursor,
            ctx,
            value.scalar()?,
            domain,
            bounds,
        )));
    }
    cast_value(body, ctx, value, source, target)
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
        let raw = apply_integer_sign(&mut body.cursor, ctx, magnitude, negative);
        let source = integer_type(ctx, Integer::U64).into();
        return numeric_cast(body, ctx, raw, source, target);
    }
    match (integer_domain(ctx, source), integer_domain(ctx, target)) {
        (Some(from), Some(to)) if to.bits() == 64 => {
            Ok(integer_payload(&mut body.cursor, ctx, value, from))
        }
        (Some(from), Some(to)) => {
            if Repr::Integer(to).holds(from) {
                return Ok(value);
            }
            let bits = if from.bits() == 64 {
                body.cursor.num(ctx, NumOpcode::I32WrapI64, vec![value])
            } else {
                value
            };
            Ok(normalize_integer(&mut body.cursor, ctx, bits, to))
        }
        (Some(from), None) if target.deref(ctx).is::<perry_mir::BigIntType>() => {
            let raw = integer_payload(&mut body.cursor, ctx, value, from);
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
            Ok(number_to_integer(&mut body.cursor, ctx, value, to, None))
        }
        _ => bail_internal!(
            "unsupported numeric representation conversion: source={}, target={}",
            source.disp(ctx),
            target.disp(ctx)
        ),
    }
}

pub(crate) fn cast_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Carriers<Value>,
    source: TypeHandle,
    target: TypeHandle,
) -> Result<Carriers<Value>> {
    if source == target || (is_numeric_type(ctx, source) && is_numeric_type(ctx, target)) {
        return Ok(value);
    }
    if is_numeric_type(ctx, target) {
        let (tag, payload) = tag_scalar(&mut body.cursor, ctx, value.scalar()?, source)?;
        return Ok(Carriers::Numeric { tag, payload });
    }
    let value = match value {
        Carriers::Scalar(value) => numeric_cast(body, ctx, value, source, target)?,
        Carriers::Numeric { tag, payload } => untag_numeric(body, ctx, tag, payload, target)?,
    };
    Ok(Carriers::Scalar(value))
}

/// The tag and payload of operand `index`, tagging a fixed-width or float operand.
pub(crate) fn numeric_operand(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    index: usize,
) -> Result<(Value, Value)> {
    let operand = op.deref(ctx).get_operand(index);
    let source = operand.get_type(ctx);
    let value = body.mapped_value(ctx, operand)?;
    if is_numeric_type(ctx, source) {
        value.numeric()
    } else {
        tag_scalar(&mut body.cursor, ctx, value.scalar()?, source)
    }
}

/// Tag and payload of `value`, whose `source` type is a fixed-width integer, a float or an
/// optional float.
fn tag_scalar(
    cursor: &mut Cursor,
    ctx: &mut Context,
    value: Value,
    source: TypeHandle,
) -> Result<(Value, Value)> {
    if let Some(states) = perry_mir::absence(ctx, source) {
        let float = cursor.i32_const(ctx, FLOAT);
        let mut tag = float;
        for &marker in states.sentinels() {
            let matches = crate::sentinel::is_sentinel(cursor, ctx, value.into(), source, marker)?;
            let marker = cursor.i32_const(ctx, marker.tag());
            tag = cursor.select(ctx, matches, marker, tag);
        }
        let absent = cursor.num(ctx, NumOpcode::I32Ne, vec![tag, float]);
        let float_bits = cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![value]);
        let zero = cursor.i64_const(ctx, 0);
        let payload = cursor.select(ctx, absent, zero, float_bits);
        return Ok((tag, payload));
    }
    let (tag, payload) = if let Some(domain) = integer_domain(ctx, source) {
        (domain.tag(), integer_payload(cursor, ctx, value, domain))
    } else {
        (
            FLOAT,
            cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![value]),
        )
    };
    Ok((cursor.i32_const(ctx, tag), payload))
}

fn untag_numeric(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    tag: Value,
    payload: Value,
    target: TypeHandle,
) -> Result<Value> {
    if repr(ctx, target)? == Repr::F64 {
        let optional = body
            .cursor
            .i32_const(ctx, i32::from(perry_mir::absence(ctx, target).is_some()));
        return Ok(body.runtime(ctx, Runtime::NumberFloat, vec![tag, payload, optional]));
    }
    let float = body
        .cursor
        .num(ctx, NumOpcode::F64ReinterpretI64, vec![payload]);
    let float = numeric_cast(body, ctx, float, FP64Type::get(ctx).into(), target)?;
    let integer = numeric_cast(
        body,
        ctx,
        payload,
        integer_type(ctx, Integer::I64).into(),
        target,
    )?;
    let float_tag = body.cursor.i32_const(ctx, FLOAT);
    let is_float = body.cursor.num(ctx, NumOpcode::I32Eq, vec![tag, float_tag]);
    Ok(body.cursor.select(ctx, is_float, float, integer))
}

pub(crate) fn binary(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    kind: BinaryKind,
) -> Result<Carriers<Value>> {
    let ty = op.deref(ctx).get_result(0).get_type(ctx);
    if !ty.deref(ctx).is::<NumericType>() {
        let operands = body.operands(ctx, op)?;
        let divisor = crate::repr::nonzero_i32_constant(ctx, op.deref(ctx).get_operand(1));
        return scalar_binary(body, ctx, kind, ty, operands, divisor).map(Carriers::Scalar);
    }
    let (at, a) = numeric_operand(body, ctx, op, 0)?;
    let (bt, b) = numeric_operand(body, ctx, op, 1)?;
    let function = match kind {
        BinaryKind::Add => Runtime::NumberAdd,
        BinaryKind::Sub => Runtime::NumberSub,
        BinaryKind::Mul => Runtime::NumberMul,
        BinaryKind::Rem => Runtime::NumberRem,
        BinaryKind::Div => {
            let float = FP64Type::get(ctx).into();
            let a = untag_numeric(body, ctx, at, a, float)?;
            let b = untag_numeric(body, ctx, bt, b, float)?;
            let quotient = body.cursor.num(ctx, NumOpcode::F64Div, vec![a, b]);
            return cast_value(body, ctx, Carriers::Scalar(quotient), float, ty);
        }
    };
    Ok(tagged_call(body, ctx, function, vec![at, a, bt, b]))
}

pub(crate) fn tagged_call(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    function: Runtime,
    mut args: Vec<Value>,
) -> Carriers<Value> {
    let slot = body.numeric_result_slot(ctx);
    args.push(slot);
    let tag = body.runtime(ctx, function, args);
    let payload = body.cursor.load(ctx, MemKind::I64, slot, 0);
    Carriers::Numeric { tag, payload }
}

fn scalar_binary(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    kind: BinaryKind,
    ty: TypeHandle,
    operands: Vec<Value>,
    divisor: Option<i32>,
) -> Result<Value> {
    if ty.deref(ctx).is::<perry_mir::BigIntType>() {
        let runtime = match kind {
            BinaryKind::Add => Runtime::StdBigintAdd,
            BinaryKind::Sub => Runtime::StdBigintSub,
            BinaryKind::Mul => Runtime::StdBigintMul,
            BinaryKind::Div => Runtime::StdBigintDiv,
            BinaryKind::Rem => Runtime::StdBigintRem,
        };
        let value = body.runtime(ctx, runtime, operands);
        let status = body.runtime(ctx, Runtime::Status, vec![]);
        crate::exceptions::throw_status_if(body, ctx, status, status);
        return Ok(value);
    }
    if let Some(domain) = integer_domain(ctx, ty) {
        let opcode = match (kind, domain.bits() == 64, domain.signed()) {
            (BinaryKind::Add, false, _) => NumOpcode::I32Add,
            (BinaryKind::Sub, false, _) => NumOpcode::I32Sub,
            (BinaryKind::Mul, false, _) => NumOpcode::I32Mul,
            (BinaryKind::Div, false, true) => NumOpcode::I32DivS,
            (BinaryKind::Div, false, false) => NumOpcode::I32DivU,
            (BinaryKind::Rem, false, true) => NumOpcode::I32RemS,
            (BinaryKind::Rem, false, false) => NumOpcode::I32RemU,
            (BinaryKind::Add, true, _) => NumOpcode::I64Add,
            (BinaryKind::Sub, true, _) => NumOpcode::I64Sub,
            (BinaryKind::Mul, true, _) => NumOpcode::I64Mul,
            (BinaryKind::Div, true, true) => NumOpcode::I64DivS,
            (BinaryKind::Div, true, false) => NumOpcode::I64DivU,
            (BinaryKind::Rem, true, true) => NumOpcode::I64RemS,
            (BinaryKind::Rem, true, false) => NumOpcode::I64RemU,
        };
        let value = body.cursor.num(ctx, opcode, operands);
        return Ok(normalize_integer(&mut body.cursor, ctx, value, domain));
    }
    if !ty.deref(ctx).is::<FP64Type>() {
        bail_internal!("{kind:?} requires a resolved numeric representation");
    }
    Ok(match kind {
        BinaryKind::Rem => remainder(body, ctx, operands, divisor),
        BinaryKind::Add => body.cursor.num(ctx, NumOpcode::F64Add, operands),
        BinaryKind::Sub => body.cursor.num(ctx, NumOpcode::F64Sub, operands),
        BinaryKind::Mul => body.cursor.num(ctx, NumOpcode::F64Mul, operands),
        BinaryKind::Div => body.cursor.num(ctx, NumOpcode::F64Div, operands),
    })
}

fn remainder(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    operands: Vec<Value>,
    constant: Option<i32>,
) -> Value {
    let (dividend, divisor) = (operands[0], operands[1]);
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

/// Compare two scalars of MIR type `ty`: floats and integers by value, references (and
/// optional references) by address, which only answers identity.
pub(crate) fn scalar_comparison(
    cursor: &mut Cursor,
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
    Ok(cursor.num(ctx, comparison_opcode(kind, integer), vec![left, right]))
}

pub(crate) fn compare_order(
    cursor: &mut Cursor,
    ctx: &mut Context,
    kind: CompareKind,
    order: Value,
    reversed: bool,
) -> Value {
    let zero = cursor.i32_const(ctx, 0);
    let values = if reversed {
        vec![zero, order]
    } else {
        vec![order, zero]
    };
    cursor.num(ctx, comparison_opcode(kind, Some(Integer::I32)), values)
}

pub(crate) fn numeric_comparison(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    kind: CompareKind,
) -> Result<Value> {
    let (left, right) = (op.deref(ctx).get_operand(0), op.deref(ctx).get_operand(1));
    let (at, ap) = body.mapped_value(ctx, left)?.numeric()?;
    let (bt, bp) = body.mapped_value(ctx, right)?.numeric()?;
    let relation = body.runtime(ctx, Runtime::NumberRelation, vec![at, ap, bt, bp]);
    let mask = body.cursor.i32_const(ctx, kind.accepted_relations());
    let selected = body
        .cursor
        .num(ctx, NumOpcode::I32And, vec![relation, mask]);
    let zero = body.cursor.i32_const(ctx, 0);
    Ok(body.cursor.num(ctx, NumOpcode::I32Ne, vec![selected, zero]))
}

pub(crate) fn apply_integer_sign(
    cursor: &mut Cursor,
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
    let zero = cursor.zero(ctx, value.get_type(ctx));
    let inverted = cursor.num(ctx, opcode, vec![zero, value]);
    cursor.select(ctx, negative, inverted, value)
}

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
    let magnitude = crate::numeric::apply_integer_sign(&mut body.cursor, ctx, raw, negative);
    let size = body.cursor.i32_const(ctx, bigint::SIZE as i32);
    let value = crate::memory::alloc(body, ctx, size);
    body.cursor
        .store(ctx, MemKind::I64, value, bigint::MAGNITUDE, magnitude);
    body.cursor
        .store(ctx, MemKind::I32, value, bigint::NEGATIVE, negative);
    let extra_len = body.cursor.i32_const(ctx, 0);
    body.cursor
        .store(ctx, MemKind::I32, value, bigint::EXTRA_LEN, extra_len);
    Ok(value)
}

use perry_abi::layout::bigint;
use perry_wit_diagnostics::{codes, ensure_diag};
