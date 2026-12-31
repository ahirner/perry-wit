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
use pliron::{
    basic_block::BasicBlock,
    context::{Context, Ptr},
    r#type::TypeHandle,
    value::Value,
};
use pliron_wasm::attrs::MemKind;

pub(crate) fn promise_value_bits(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
) -> Result<Value> {
    let value = body.mapped(ctx, value)?;
    Ok(body.cursor.slot_bits(ctx, value))
}

pub(crate) fn load_promise_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    promise: Value,
    ty: TypeHandle,
) -> Result<Value> {
    slots::load_slot_value(body, ctx, promise, promises::VALUE, ty)
}

/// `return value` in a step function: fulfil the frame's promise.
pub(crate) fn settle_return(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    frame: Value,
    value: Option<Value>,
) -> Result<()> {
    let promise = body.cursor.load(ctx, MemKind::I32, frame, PROMISE);
    let bits = match value {
        Some(value) => promise_value_bits(body, ctx, value)?,
        None => body.cursor.i64_const(ctx, 0),
    };
    body.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
    finish_frame(body, ctx, frame);
    body.cursor.ret(ctx, vec![]);
    Ok(())
}

pub(crate) fn finish_frame(body: &mut Body<'_, '_>, ctx: &mut Context, frame: Value) {
    if body.state.collectible {
        let pin = body.cursor.load(ctx, MemKind::I32, frame, PIN);
        body.runtime_void(ctx, Runtime::GcUnpin, vec![pin]);
    }
    memory::leave_roots(body, ctx);
}

/// The throw target of a step function: reject the frame's promise.
pub(crate) fn reject_block(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    frame: Value,
) -> Ptr<BasicBlock> {
    let i32 = i32_type(ctx);
    let block = body.cursor.new_block(ctx, vec![i32]);
    body.in_block(block, |b| {
        let promise = b.cursor.load(ctx, MemKind::I32, frame, PROMISE);
        let status = block.deref(ctx).get_argument(0);
        b.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
        finish_frame(b, ctx, frame);
        b.cursor.ret(ctx, vec![]);
    });
    block
}
