//! Suspend an async frame or transfer its result.
use crate::{
    emit::{Body, host, memory, runtime::Runtime},
    repr::i32_type,
    value::{exceptions, promise},
};
/// Frame header: dispatch kind, resume state, result promise, awaited promise.
use perry_abi::layout::async_frame::{AWAITED, PROMISE, STATE};
use perry_abi::layout::{async_frame::OBSERVER, promise as promises};
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{context::Ptr, operation::Operation, r#type::Typed};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// `await promise` inside a step function.
pub(crate) fn lower_await(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<()> {
    let promise = body.operand(op, 0)?;
    let i32 = i32_type(body.ctx);
    let take = body.new_block(vec![i32]);
    let Some(step) = body.frame.as_mut() else {
        bail_internal!("await outside an async function");
    };
    let (frame, mir) = (step.frame, step.mir);
    step.resumes.push(take);
    let state = step.resumes.len() as i32;

    let awaited = op.deref(body.ctx).get_operand(0);
    let state = body.i32_const(state);
    body.store(MemKind::I32, frame, STATE, state);
    body.store(MemKind::I32, frame, AWAITED, promise);
    let offset = body.i32_const(OBSERVER as i32);
    let observer = body.num(NumOpcode::I32Add, vec![frame, offset]);
    body.runtime_void(Runtime::PromiseWait, vec![promise, frame, observer]);
    memory::leave_roots(body);
    body.ret(vec![]);

    body.block = take;
    let promise = take.deref(body.ctx).get_argument(0);
    let zero = body.i32_const(0);
    body.store(MemKind::I32, frame, AWAITED, zero);
    if body.state.program_facts.may_reject(&mir, awaited) {
        let settled = body.load(MemKind::I32, promise, promises::STATE);
        let rejected_state = body.i32_const(promises::REJECTED as i32);
        let rejected = body.num(NumOpcode::I32Eq, vec![settled, rejected_state]);
        // A rejection makes its exception object pending again and throws its status.
        let fulfilled = body.enter_if(rejected);
        let status = body.runtime(Runtime::PromiseRethrow, vec![promise]);
        let (throw, args) = exceptions::throw_target(body, status);
        body.br(throw, args);
        body.block = fulfilled;
    }
    let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
    let value = promise::load_promise_value(body, promise, ty)?;
    body.define(op, value);
    Ok(())
}

pub(crate) fn forward_return(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<()> {
    let job = body.operand(op, 0)?;
    let Some(frame) = body.frame.as_deref().map(|f| f.frame) else {
        bail_internal!("forward outside an async function")
    };
    let promise = body.load(MemKind::I32, frame, PROMISE);
    body.runtime(Runtime::PromiseClaim, vec![promise]);
    body.runtime_void(Runtime::PromiseAdopt, vec![promise, job]);
    promise::finish_frame(body, frame);
    body.ret(vec![]);
    Ok(())
}

/// `setTimeout(delay, value)`: an async-lowered `wait-for` whose completion settles the
/// promise with `value`.
pub(crate) fn lower_timer(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<()> {
    body.state
        .needs_import(crate::MONOTONIC_CLOCK, "setTimeout")?;
    let delay = body.operand(op, 0)?;
    let value = op.deref(body.ctx).get_operand(1);
    // Node waits at least 1 ms; NaN and smaller delays become 1 ms.
    let one = body.f64_const(1.0);
    let at_least = body.num(NumOpcode::F64Ge, vec![delay, one]);
    let delay = body.select(at_least, delay, one);
    let million = body.f64_const(1e6);
    let nanos = body.num(NumOpcode::F64Mul, vec![delay, million]);
    let nanos = body.num(NumOpcode::I64TruncSatF64S, vec![nanos]);
    let payload = value.get_type(body.ctx);
    let promise = memory::new_promise(body, payload)?;
    let bits = promise::promise_value_bits(body, value)?;
    let joined = body.new_block(vec![]);
    // With an aborted signal the timer rejects at once and never starts.
    let operands = op.deref(body.ctx).get_num_operands();
    let signal = if operands == 3 {
        Some(body.operand(op, 2)?)
    } else {
        None
    };
    if let Some(signal) = signal {
        let aborted = body.runtime(Runtime::AbortAborted, vec![signal]);
        let start = body.enter_if(aborted);
        let message = body.state.data.string("The operation was aborted");
        let message = body.i32_const(message as i32);
        body.runtime_void(Runtime::AbortReject, vec![promise, message]);
        body.br(joined, vec![]);
        body.block = start;
    }
    let status = body.host(host::ValueHost::WaitFor, vec![nanos]);
    let mask = body.i32_const(0xF);
    let subtask_state = body.num(NumOpcode::I32And, vec![status, mask]);
    let returned_state = body.i32_const(2);
    let returned = body.num(NumOpcode::I32Eq, vec![subtask_state, returned_state]);
    let later = body.enter_if(returned);
    body.runtime_void(Runtime::PromiseResolve, vec![promise, bits]);
    body.br(joined, vec![]);
    body.block = later;
    let four = body.i32_const(4);
    let handle = body.num(NumOpcode::I32ShrU, vec![status, four]);
    body.runtime_void(Runtime::SubtaskRegister, vec![handle, promise, bits]);
    body.runtime_void(Runtime::TaskJoin, vec![handle]);
    if let Some(signal) = signal {
        body.runtime_void(Runtime::AbortWatch, vec![signal, handle, promise]);
    }
    body.br(joined, vec![]);
    body.block = joined;
    body.define(op, promise);
    Ok(())
}
