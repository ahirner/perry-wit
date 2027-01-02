//! Exceptions under the status convention: throw targets, raising and catching, and the
//! exception object ops.
use crate::{
    emit::{
        Body, memory,
        runtime::{Runtime, ThrownNumber},
    },
    repr::{Repr, i32_type, repr},
    value::{promise, sentinel},
};
use perry_abi::layout::exception::{
    EXIT, TAG_BIGINT, TAG_BOOLEAN, TAG_NUMBER, TAG_STRING, TAG_UNDEFINED,
};
use perry_mir::{
    BigIntType, CatchOp, ErrorKind, ErrorNewOp, ExceptionReceiverOp, ExceptionType, ExitOp,
    RaiseOp, RethrowOp, StringType, TypedExceptionOp,
};
use perry_wit_diagnostics::{Diagnostic, Result, bail_unsupported};
use pliron::{
    basic_block::BasicBlock, context::Ptr, operation::Operation, r#type::Typed, value::Value,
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
        ErrorKind::Exit => EXIT as i32,
    }
}

/// Lower an exception operation, returning `false` for other operations.
pub(crate) fn exception_op(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<bool> {
    if let Some(error) = Operation::get_op::<ErrorNewOp>(op, body.ctx) {
        let kind = body.i32_const(status_code(error.kind(body.ctx)));
        let message = body.operand(op, 0)?;
        let mut tag = body.i32_const(TAG_STRING as i32);
        // An optional message is the null address when the error has none.
        let message_type = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
        if perry_mir::typed::<perry_mir::OptionalType>(body.ctx, message_type).is_some() {
            let undefined = body.i32_const(TAG_UNDEFINED as i32);
            tag = body.select(message, tag, undefined);
        }
        let message = body.num(NumOpcode::I64ExtendI32U, vec![message]);
        let value = body.runtime(Runtime::ExceptionNew, vec![kind, tag, message]);
        body.define(op, value);
        return Ok(true);
    }
    if let Some(make) = Operation::get_op::<TypedExceptionOp>(op, body.ctx) {
        let ty = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
        let tag = body.state.exception_tag(make.site(body.ctx).0, ty);
        let tag = body.i32_const(tag as i32);
        let kind = body.i32_const(status_code(ErrorKind::Value));
        let receiver = body.operand(op, 0)?;
        let bits = body.num(NumOpcode::I64ExtendI32U, vec![receiver]);
        let exception = body.runtime(Runtime::ExceptionNew, vec![kind, tag, bits]);
        body.define(op, exception);
        return Ok(true);
    }
    if let Some(read) = Operation::get_op::<ExceptionReceiverOp>(op, body.ctx) {
        let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let layout = perry_mir::optional_value(body.ctx, ty)
            .ok_or_else(|| Diagnostic::internal("an exception receiver is optional"))?;
        let tag = body.state.exception_tag(read.site(body.ctx).0, layout);
        let expected = body.i32_const(tag as i32);
        let exception = body.operand(op, 0)?;
        let tag = body.load(MemKind::I32, exception, perry_abi::layout::exception::TAG);
        let matches = body.num(NumOpcode::I32Eq, vec![tag, expected]);
        let receiver = body.load(MemKind::I32, exception, perry_abi::layout::exception::VALUE);
        let null = body.i32_const(perry_abi::layout::descriptor::NULL_REF);
        let value = body.select(matches, receiver, null);
        body.define(op, value);
        return Ok(true);
    }
    if Operation::get_op::<RaiseOp>(op, body.ctx).is_some() {
        let exception = thrown(body, op)?;
        let status = body.runtime(Runtime::ExceptionRaise, vec![exception]);
        body.define(op, status);
        return Ok(true);
    }
    if Operation::get_op::<ExitOp>(op, body.ctx).is_some() {
        let code = body.operand(op, 0)?;
        let status = body.runtime(Runtime::Exit, vec![code]);
        body.define(op, status);
        return Ok(true);
    }
    if Operation::get_op::<RethrowOp>(op, body.ctx).is_some() {
        let status = body.operand(op, 0)?;
        let throw = throw_block(body);
        body.br(throw, vec![status]);
        return Ok(true);
    }
    if Operation::get_op::<CatchOp>(op, body.ctx).is_some() {
        let status = body.operand(op, 0)?;
        let value = body.runtime(Runtime::ExceptionCatch, vec![status]);
        body.define(op, value);
        return Ok(true);
    }
    Ok(false)
}

/// Test the native exception kind, as [perry_abi::layout::exception::is].
pub(crate) fn exception_in(body: &mut Body<'_, '_>, exception: Value, statuses: Value) -> Value {
    let status = body.load(MemKind::I32, exception, perry_abi::layout::exception::KIND);
    let shifted = body.num(NumOpcode::I32ShrU, vec![statuses, status]);
    let bits = body.i32_const(u32::BITS as i32);
    let in_range = body.num(NumOpcode::I32LtU, vec![status, bits]);
    body.num(NumOpcode::I32And, vec![shifted, in_range])
}

/// The exception object `op`'s operand throws: itself, or a thrown value boxed.
pub(crate) fn thrown(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<Value> {
    thrown_operand(body, op, 0)
}

pub(crate) fn thrown_operand(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    operand_index: usize,
) -> Result<Value> {
    let value = body.operand(op, operand_index)?;
    let source = op.deref(body.ctx).get_operand(operand_index);
    let ty = source.get_type(body.ctx);
    if ty.deref(body.ctx).is::<ExceptionType>() {
        return Ok(value);
    }
    if ty.deref(body.ctx).is::<perry_mir::JsonType>() {
        return Ok(body.runtime(Runtime::StdJsonToException, vec![value]));
    }
    let inner = perry_mir::present_type(body.ctx, ty);
    let tag = match repr(body.ctx, inner)? {
        Repr::F64 => TAG_NUMBER,
        Repr::Bool => TAG_BOOLEAN,
        _ if inner.deref(body.ctx).is::<StringType>() => TAG_STRING,
        _ if inner.deref(body.ctx).is::<BigIntType>() => TAG_BIGINT,
        _ => bail_unsupported!("this value cannot be thrown yet"),
    };
    body.state.bigint_values |= tag == TAG_BIGINT;
    if !body.state.program_facts.definitely_absent(body.ctx, source) {
        if tag == TAG_NUMBER {
            let number = if body.state.program_facts.exact_integer(body.ctx, source) {
                ThrownNumber::Integer
            } else {
                ThrownNumber::Any
            };
            body.state.thrown_numbers = body.state.thrown_numbers.max(number);
        }
        body.state.thrown_bigints |= tag == TAG_BIGINT;
    }
    let kind = body.i32_const(status_code(ErrorKind::Value));
    let mut tag = body.i32_const(tag as i32);
    if inner != ty {
        let null = sentinel::absence_test(body, value, ty, perry_mir::Absence::Null)?;
        let undefined = sentinel::absence_test(body, value, ty, perry_mir::Absence::Undefined)?;
        let null_tag = body.i32_const(perry_abi::layout::exception::TAG_NULL as i32);
        let undefined_tag = body.i32_const(perry_abi::layout::exception::TAG_UNDEFINED as i32);
        tag = body.select(null, null_tag, tag);
        tag = body.select(undefined, undefined_tag, tag);
    }
    let bits = body.slot_bits(value);
    Ok(body.runtime(Runtime::ExceptionNew, vec![kind, tag, bits]))
}

/// The block that returns zero results with the status in its argument.
fn throw_block(body: &mut Body<'_, '_>) -> Ptr<BasicBlock> {
    if let Some(block) = body.exits.throw_block {
        return block;
    }
    if let Some(frame) = body.frame.as_deref().map(|f| f.frame) {
        let block = promise::reject_block(body, frame);
        body.exits.throw_block = Some(block);
        return block;
    }
    let i32 = i32_type(body.ctx);
    let block = body.new_block(vec![i32]);
    body.in_block(block, |b| {
        let results = b.exits.results.clone();
        let mut values: Vec<_> = results.into_iter().map(|ty| b.zero(ty)).collect();
        values.push(block.deref(b.ctx).get_argument(0));
        memory::leave_roots(b);
        b.ret(values);
    });
    body.exits.throw_block = Some(block);
    block
}

/// Where an exception goes: the landing of an op followed by `perry.caught`, or out of the
/// function.
pub(crate) fn throw_target(
    body: &mut Body<'_, '_>,
    status: Value,
) -> (Ptr<BasicBlock>, Vec<Value>) {
    debug_assert!(
        body.exits.throws,
        "throwing op in a function classified as non-throwing"
    );
    // The landing stays in place for later throws of the same op.
    let Some((landing, types)) = body.exits.landing.take() else {
        return (throw_block(body), vec![status]);
    };
    let mut args = Vec::with_capacity(types.len() + 1);
    args.push(status);
    for &ty in &types {
        args.push(body.zero(ty));
    }
    body.exits.landing = Some((landing, types));
    (landing, args)
}

/// Branch to the exception handler with `kind` when `failed` is non-zero, continuing on the normal path otherwise.
pub(crate) fn throw_if(body: &mut Body<'_, '_>, failed: Value, kind: ErrorKind) {
    let raise = body.new_block(vec![]);
    let next = body.new_block(vec![]);
    body.cond_br(failed, (raise, vec![]), (next, vec![]));
    body.in_block(raise, |b| {
        let status = b.i32_const(status_code(kind));
        let status = b.runtime(Runtime::ExceptionImplicit, vec![status]);
        let (target, args) = throw_target(b, status);
        b.br(target, args);
    });
    body.block = next;
}

pub(crate) fn check_status(body: &mut Body<'_, '_>) {
    let status = body.runtime(Runtime::Status, vec![]);
    throw_status(body, status);
}

pub(crate) fn throw_status(body: &mut Body<'_, '_>, status: Value) {
    let throw = throw_target(body, status);
    body.br_if(status, throw);
}
