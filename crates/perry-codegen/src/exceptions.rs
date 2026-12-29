//! Exceptions under the status convention: throw targets, raising and catching, and the
//! exception object ops.
use crate::builder::Cursor;
use crate::{
    body::Body,
    repr::{Repr, i32_type, repr},
    runtime::{Runtime, ThrownNumber},
};
use perry_abi::layout::exception::{
    TAG_BIGINT, TAG_BOOLEAN, TAG_NUMBER, TAG_STRING, TAG_UNDEFINED,
};
use perry_mir::{
    BigIntType, CatchOp, ErrorKind, ErrorNewOp, ExceptionReceiverOp, ExceptionType, ExitOp,
    RaiseOp, RethrowOp, StringType, TypedExceptionOp,
};
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_unsupported;
use pliron::{
    basic_block::BasicBlock,
    context::{Context, Ptr},
    operation::Operation,
    r#type::Typed,
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// Return the non-zero status code for an exception `kind` (0 represents normal completion).
fn status_code(kind: ErrorKind) -> i32 {
    match kind {
        ErrorKind::Any => 3,
        ErrorKind::TypeError => 1,
        ErrorKind::RangeError => 2,
        ErrorKind::ReferenceError => 6,
        ErrorKind::SyntaxError => 7,
        ErrorKind::Value => 4,
        ErrorKind::Exit => 5,
    }
}

/// Lower an exception operation, returning `false` for other operations.
pub(crate) fn exception_op(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<bool> {
    if let Some(error) = Operation::get_op::<ErrorNewOp>(op, ctx) {
        let kind = body.cursor.i32_const(ctx, status_code(error.kind(ctx)));
        let message = body.operand(ctx, op, 0)?;
        let mut tag = body.cursor.i32_const(ctx, TAG_STRING as i32);
        // An optional message is the null address when the error has none.
        let message_type = op.deref(ctx).get_operand(0).get_type(ctx);
        if perry_mir::typed::<perry_mir::OptionalType>(ctx, message_type).is_some() {
            let undefined = body.cursor.i32_const(ctx, TAG_UNDEFINED as i32);
            tag = body.cursor.select(ctx, message, tag, undefined);
        }
        let message = body
            .cursor
            .num(ctx, NumOpcode::I64ExtendI32U, vec![message]);
        let value = body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
        body.define(ctx, op, value);
        return Ok(true);
    }
    if let Some(make) = Operation::get_op::<TypedExceptionOp>(op, ctx) {
        let ty = op.deref(ctx).get_operand(0).get_type(ctx);
        let tag = body.state.exception_tag(make.site(ctx).0, ty);
        let tag = body.cursor.i32_const(ctx, tag as i32);
        let kind = body.cursor.i32_const(ctx, status_code(ErrorKind::Value));
        let receiver = body.operand(ctx, op, 0)?;
        let bits = body
            .cursor
            .num(ctx, NumOpcode::I64ExtendI32U, vec![receiver]);
        let exception = body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, bits]);
        body.define(ctx, op, exception);
        return Ok(true);
    }
    if let Some(read) = Operation::get_op::<ExceptionReceiverOp>(op, ctx) {
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let layout = perry_mir::optional_value(ctx, ty).expect("verified native payload type");
        let tag = body.state.exception_tag(read.site(ctx).0, layout);
        let expected = body.cursor.i32_const(ctx, tag as i32);
        let exception = body.operand(ctx, op, 0)?;
        let tag = body.cursor.load(
            ctx,
            MemKind::I32,
            exception,
            perry_abi::layout::exception::TAG,
        );
        let matches = body.cursor.num(ctx, NumOpcode::I32Eq, vec![tag, expected]);
        let receiver = body.cursor.load(
            ctx,
            MemKind::I32,
            exception,
            perry_abi::layout::exception::VALUE,
        );
        let null = body
            .cursor
            .i32_const(ctx, perry_abi::layout::descriptor::NULL_REF);
        let value = body.cursor.select(ctx, matches, receiver, null);
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<RaiseOp>(op, ctx).is_some() {
        let exception = thrown(body, ctx, op)?;
        let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        body.define(ctx, op, status);
        return Ok(true);
    }
    if Operation::get_op::<ExitOp>(op, ctx).is_some() {
        let code = body.operand(ctx, op, 0)?;
        let status = body.runtime(ctx, Runtime::Exit, vec![code]);
        body.define(ctx, op, status);
        return Ok(true);
    }
    if Operation::is_op::<perry_mir::UnreachableOp>(op, ctx) {
        body.cursor.trap(ctx);
        return Ok(true);
    }
    if Operation::get_op::<RethrowOp>(op, ctx).is_some() {
        let status = body.operand(ctx, op, 0)?;
        let throw = throw_block(body, ctx);
        body.cursor.br(ctx, throw, vec![status]);
        return Ok(true);
    }
    if Operation::get_op::<CatchOp>(op, ctx).is_some() {
        let status = body.operand(ctx, op, 0)?;
        let value = body.runtime(ctx, Runtime::ExceptionCatch, vec![status]);
        body.define(ctx, op, value);
        return Ok(true);
    }
    Ok(false)
}

/// Test the native exception kind, as [perry_abi::layout::exception::is].
pub(crate) fn exception_in(
    cursor: &mut Cursor,
    ctx: &mut Context,
    exception: Value,
    statuses: Value,
) -> Value {
    let status = cursor.load(
        ctx,
        MemKind::I32,
        exception,
        perry_abi::layout::exception::KIND,
    );
    let shifted = cursor.num(ctx, NumOpcode::I32ShrU, vec![statuses, status]);
    let bits = cursor.i32_const(ctx, u32::BITS as i32);
    let in_range = cursor.num(ctx, NumOpcode::I32LtU, vec![status, bits]);
    cursor.num(ctx, NumOpcode::I32And, vec![shifted, in_range])
}

/// The exception object `op`'s operand throws: itself, or a thrown value boxed.
pub(crate) fn thrown(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<Value> {
    thrown_operand(body, ctx, op, 0)
}

pub(crate) fn thrown_operand(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    operand_index: usize,
) -> Result<Value> {
    let value = body.operand(ctx, op, operand_index)?;
    let source = op.deref(ctx).get_operand(operand_index);
    let ty = source.get_type(ctx);
    if ty.deref(ctx).is::<ExceptionType>() {
        return Ok(value);
    }
    if ty.deref(ctx).is::<perry_mir::JsonType>() {
        return Ok(body.runtime(ctx, Runtime::StdJsonToException, vec![value]));
    }
    let inner = perry_mir::present_type(ctx, ty);
    let tag = match repr(ctx, inner)? {
        Repr::F64 => TAG_NUMBER,
        Repr::Bool => TAG_BOOLEAN,
        _ if inner.deref(ctx).is::<StringType>() => TAG_STRING,
        _ if inner.deref(ctx).is::<BigIntType>() => TAG_BIGINT,
        _ => bail_unsupported!("this value cannot be thrown yet"),
    };
    body.state.bigint_values |= tag == TAG_BIGINT;
    if !body.state.program_facts.definitely_absent(ctx, source) {
        if tag == TAG_NUMBER {
            let number = if body.state.program_facts.exact_integer(ctx, source) {
                ThrownNumber::Integer
            } else {
                ThrownNumber::Any
            };
            body.state.thrown_numbers = body.state.thrown_numbers.max(number);
        }
        body.state.thrown_bigints |= tag == TAG_BIGINT;
    }
    let kind = body.cursor.i32_const(ctx, status_code(ErrorKind::Value));
    let mut tag = body.cursor.i32_const(ctx, tag as i32);
    if inner != ty {
        let null = crate::sentinel::absence_test(
            &mut body.cursor,
            ctx,
            value,
            ty,
            perry_mir::Absence::Null,
        )?;
        let undefined = crate::sentinel::absence_test(
            &mut body.cursor,
            ctx,
            value,
            ty,
            perry_mir::Absence::Undefined,
        )?;
        let null_tag = body
            .cursor
            .i32_const(ctx, perry_abi::layout::exception::TAG_NULL as i32);
        let undefined_tag = body
            .cursor
            .i32_const(ctx, perry_abi::layout::exception::TAG_UNDEFINED as i32);
        tag = body.cursor.select(ctx, null, null_tag, tag);
        tag = body.cursor.select(ctx, undefined, undefined_tag, tag);
    }
    let bits = body.cursor.slot_bits(ctx, value);
    Ok(body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, bits]))
}

/// The block that returns zero results with the status in its argument.
pub(crate) fn throw_block(body: &mut Body<'_, '_>, ctx: &mut Context) -> Ptr<BasicBlock> {
    if let Some(block) = body.exits.throw_block {
        return block;
    }
    if let Some(frame) = body.frame.as_deref().map(|f| f.frame) {
        let block = crate::promise::reject_block(body, ctx, frame);
        body.exits.throw_block = Some(block);
        return block;
    }
    let i32 = i32_type(ctx);
    let block = body.cursor.new_block(ctx, vec![i32]);
    body.in_block(block, |b| {
        let mut values = Vec::with_capacity(b.exits.results.len() + 1);
        for index in 0..b.exits.results.len() {
            let zero = b.cursor.zero(ctx, b.exits.results[index]);
            values.push(zero);
        }
        values.push(block.deref(ctx).get_argument(0));
        crate::memory::leave_roots(b, ctx);
        b.cursor.ret(ctx, values);
    });
    body.exits.throw_block = Some(block);
    block
}

/// Where an exception goes: the landing of an op followed by `perry.caught`, or out of the
/// function.
pub(crate) fn throw_target(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    status: Value,
) -> (Ptr<BasicBlock>, Vec<Value>) {
    debug_assert!(
        body.exits.throws,
        "throwing op in a function classified as non-throwing"
    );
    // The landing stays in place for later throws of the same op.
    let Some((landing, types)) = body.exits.landing.take() else {
        return (throw_block(body, ctx), vec![status]);
    };
    let mut args = Vec::with_capacity(types.len() + 1);
    args.push(status);
    for &ty in &types {
        args.push(body.cursor.zero(ctx, ty));
    }
    body.exits.landing = Some((landing, types));
    (landing, args)
}

/// Branch to the exception handler with `kind` when `failed` is non-zero, continuing on the normal path otherwise.
pub(crate) fn throw_if(body: &mut Body<'_, '_>, ctx: &mut Context, failed: Value, kind: ErrorKind) {
    let raise = body.cursor.new_block(ctx, vec![]);
    let next = body.cursor.new_block(ctx, vec![]);
    body.cursor
        .cond_br(ctx, failed, (raise, vec![]), (next, vec![]));
    body.in_block(raise, |b| {
        let status = b.cursor.i32_const(ctx, status_code(kind));
        let status = b.runtime(ctx, Runtime::ExceptionImplicit, vec![status]);
        let (target, args) = throw_target(b, ctx, status);
        b.cursor.br(ctx, target, args);
    });
    body.cursor.block = next;
}

/// Throw with `status` if `failed` is non-zero.
pub(crate) fn throw_status_if(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    failed: Value,
    status: Value,
) {
    let throw = throw_target(body, ctx, status);
    body.cursor.br_if(ctx, failed, throw);
}
