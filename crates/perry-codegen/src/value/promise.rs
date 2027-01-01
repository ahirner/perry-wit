//! Read and settle a promise carried by an async frame.
use crate::{
    emit::{Body, memory, runtime::Runtime},
    repr::i32_type,
    value::slots,
};
/// Frame header: dispatch kind, resume state, result promise, awaited promise.
use perry_abi::layout::async_frame::PROMISE;
use perry_abi::layout::{async_frame::PIN, promise as promises};
use perry_wit_diagnostics::Result;
use pliron::{basic_block::BasicBlock, context::Ptr, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::MemKind;

pub(crate) fn promise_value_bits(body: &mut Body<'_, '_>, value: Value) -> Result<Value> {
    let value = body.mapped(value)?;
    Ok(body.slot_bits(value))
}

pub(crate) fn load_promise_value(
    body: &mut Body<'_, '_>,
    promise: Value,
    ty: TypeHandle,
) -> Result<Value> {
    slots::load_slot_value(body, promise, promises::VALUE, ty)
}

/// `return value` in a step function: fulfil the frame's promise.
pub(crate) fn settle_return(
    body: &mut Body<'_, '_>,
    frame: Value,
    value: Option<Value>,
) -> Result<()> {
    let promise = body.load(MemKind::I32, frame, PROMISE);
    let bits = match value {
        Some(value) => promise_value_bits(body, value)?,
        None => body.i64_const(0),
    };
    body.runtime_void(Runtime::PromiseResolve, vec![promise, bits]);
    finish_frame(body, frame);
    body.ret(vec![]);
    Ok(())
}

pub(crate) fn finish_frame(body: &mut Body<'_, '_>, frame: Value) {
    if body.state.collectible {
        let pin = body.load(MemKind::I32, frame, PIN);
        body.runtime_void(Runtime::GcUnpin, vec![pin]);
    }
    memory::leave_roots(body);
}

/// The throw target of a step function: reject the frame's promise.
pub(crate) fn reject_block(body: &mut Body<'_, '_>, frame: Value) -> Ptr<BasicBlock> {
    let i32 = i32_type(body.ctx);
    let block = body.new_block(vec![i32]);
    body.in_block(block, |b| {
        let promise = b.load(MemKind::I32, frame, PROMISE);
        let status = block.deref(b.ctx).get_argument(0);
        b.runtime_void(Runtime::PromiseReject, vec![promise, status]);
        finish_frame(b, frame);
        b.ret(vec![]);
    });
    block
}
