//! Suspension, forwarding and timer waits in an async step.
use crate::{body::Body, repr::i32_type, runtime::Runtime};
use perry_abi::layout::promise as promises;
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::Typed,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

use perry_abi::layout::async_frame::OBSERVER;
/// Frame header: dispatch kind, resume state, result promise, awaited promise.
pub(crate) use perry_abi::layout::async_frame::{AWAITED, PROMISE, STATE};

/// `await promise` inside a step function.
pub(crate) fn lower_await(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<()> {
    let promise = body.operand(ctx, op, 0)?;
    let i32 = i32_type(ctx);
    let take = body.cursor.new_block(ctx, vec![i32]);
    let Some(step) = body.frame.as_mut() else {
        bail_internal!("await outside an async function");
    };
    let (frame, mir) = (step.frame, step.mir);
    step.resumes.push(take);
    let state = step.resumes.len() as i32;

    let awaited = op.deref(ctx).get_operand(0);
    let state = body.cursor.i32_const(ctx, state);
    body.cursor.store(ctx, MemKind::I32, frame, STATE, state);
    body.cursor
        .store(ctx, MemKind::I32, frame, AWAITED, promise);
    let offset = body.cursor.i32_const(ctx, OBSERVER as i32);
    let observer = body.cursor.num(ctx, NumOpcode::I32Add, vec![frame, offset]);
    body.runtime_void(ctx, Runtime::PromiseWait, vec![promise, frame, observer]);
    crate::memory::leave_roots(body, ctx);
    body.cursor.ret(ctx, vec![]);

    body.cursor.block = take;
    let promise = take.deref(ctx).get_argument(0);
    let zero = body.cursor.i32_const(ctx, 0);
    body.cursor.store(ctx, MemKind::I32, frame, AWAITED, zero);
    if body.state.program_facts.may_reject(&mir, awaited) {
        let settled = body
            .cursor
            .load(ctx, MemKind::I32, promise, promises::STATE);
        let rejected_state = body.cursor.i32_const(ctx, promises::REJECTED as i32);
        let rejected = body
            .cursor
            .num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
        // A rejection makes its exception object pending again and throws its status.
        let fulfilled = body.cursor.enter_if(ctx, rejected);
        let status = body.runtime(ctx, Runtime::PromiseRethrow, vec![promise]);
        let (throw, args) = crate::exceptions::throw_target(body, ctx, status);
        body.cursor.br(ctx, throw, args);
        body.cursor.block = fulfilled;
    }
    let ty = op.deref(ctx).get_result(0).get_type(ctx);
    let value = crate::promise::load_promise_value(&mut body.cursor, ctx, promise, ty)?;
    body.define_value(ctx, op, value);
    Ok(())
}

pub(crate) fn forward_return(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<()> {
    let job = body.operand(ctx, op, 0)?;
    let Some(frame) = body.frame.as_deref().map(|f| f.frame) else {
        bail_internal!("forward outside an async function")
    };
    let promise = body.cursor.load(ctx, MemKind::I32, frame, PROMISE);
    body.runtime(ctx, Runtime::PromiseClaim, vec![promise]);
    body.runtime_void(ctx, Runtime::PromiseAdopt, vec![promise, job]);
    crate::promise::finish_frame(body, ctx, frame);
    body.cursor.ret(ctx, vec![]);
    Ok(())
}

/// `setTimeout(delay, value)`: an async-lowered `wait-for` whose completion settles the
/// promise with `value`.
pub(crate) fn lower_timer(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<()> {
    body.state
        .needs_import(crate::MONOTONIC_CLOCK, "setTimeout")?;
    let delay = body.operand(ctx, op, 0)?;
    let value = op.deref(ctx).get_operand(1);
    // Node waits at least 1 ms; NaN and smaller delays become 1 ms.
    let one = body.cursor.f64_const(ctx, 1.0);
    let at_least = body.cursor.num(ctx, NumOpcode::F64Ge, vec![delay, one]);
    let delay = body.cursor.select(ctx, at_least, delay, one);
    let million = body.cursor.f64_const(ctx, 1e6);
    let nanos = body
        .cursor
        .num(ctx, NumOpcode::F64Mul, vec![delay, million]);
    let nanos = body
        .cursor
        .num(ctx, NumOpcode::I64TruncSatF64S, vec![nanos]);
    let payload = value.get_type(ctx);
    let promise = crate::memory::new_promise(body, ctx, payload)?;
    let bits = crate::promise::promise_value_bits(body, ctx, value)?;
    let joined = body.cursor.new_block(ctx, vec![]);
    // With an aborted signal the timer rejects at once and never starts.
    let operands = op.deref(ctx).get_num_operands();
    let signal = if operands == 3 {
        Some(body.operand(ctx, op, 2)?)
    } else {
        None
    };
    if let Some(signal) = signal {
        let aborted = body.runtime(ctx, Runtime::AbortAborted, vec![signal]);
        let start = body.cursor.enter_if(ctx, aborted);
        let message = body.state.data.string("The operation was aborted");
        let message = body.cursor.i32_const(ctx, message as i32);
        body.runtime_void(ctx, Runtime::AbortReject, vec![promise, message]);
        body.cursor.br(ctx, joined, vec![]);
        body.cursor.block = start;
    }
    let status = body.host(ctx, crate::host::ValueHost::WaitFor, vec![nanos]);
    let mask = body.cursor.i32_const(ctx, 0xF);
    let subtask_state = body.cursor.num(ctx, NumOpcode::I32And, vec![status, mask]);
    let returned_state = body.cursor.i32_const(ctx, 2);
    let returned = body
        .cursor
        .num(ctx, NumOpcode::I32Eq, vec![subtask_state, returned_state]);
    let later = body.cursor.enter_if(ctx, returned);
    body.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
    body.cursor.br(ctx, joined, vec![]);
    body.cursor.block = later;
    let four = body.cursor.i32_const(ctx, 4);
    let handle = body.cursor.num(ctx, NumOpcode::I32ShrU, vec![status, four]);
    body.runtime_void(ctx, Runtime::SubtaskRegister, vec![handle, promise, bits]);
    body.runtime_void(ctx, Runtime::TaskJoin, vec![handle]);
    if let Some(signal) = signal {
        body.runtime_void(ctx, Runtime::AbortWatch, vec![signal, handle, promise]);
    }
    body.cursor.br(ctx, joined, vec![]);
    body.cursor.block = joined;
    body.define(ctx, op, promise);
    Ok(())
}
