//! Promise payloads, settlement and the lifetime of an async frame.
use crate::builder::Cursor;
use crate::{
    body::Body,
    repr::i32_type,
    runtime::Runtime,
    values::{self, Carriers},
};
use perry_abi::layout::promise as promises;
use perry_wit_diagnostics::Result;
use pliron::{
    basic_block::BasicBlock,
    context::{Context, Ptr},
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::attrs::MemKind;

use perry_abi::layout::async_frame::PIN;
/// Frame header: dispatch kind, resume state, result promise, awaited promise.
pub(crate) use perry_abi::layout::async_frame::PROMISE;

/// Pack a MIR value into the promise's eight-byte slot, boxing register pairs.
pub(crate) fn promise_value_bits(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
) -> Result<Value> {
    let ty = value.get_type(ctx);
    let value = body.mapped_value(ctx, value)?;
    pack_promise_carriers(body, ctx, ty, value)
}

pub(crate) fn pack_promise_carriers(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    value: Carriers<Value>,
) -> Result<Value> {
    let slot = match value {
        Carriers::Scalar(value) => value,
        Carriers::Numeric { .. } => {
            let size = body
                .cursor
                .i32_const(ctx, perry_abi::layout::array::NUMERIC_SLOT as i32);
            let boxed = crate::memory::alloc(body, ctx, size);
            crate::slots::store_slot_value(&mut body.cursor, ctx, boxed, 0, ty, value)?;
            boxed
        }
    };
    Ok(body.cursor.slot_bits(ctx, slot))
}

pub(crate) fn load_promise_value(
    cursor: &mut Cursor,
    ctx: &mut Context,
    promise: Value,
    ty: TypeHandle,
) -> Result<Carriers<Value>> {
    if values::is_numeric_type(ctx, ty) {
        let boxed = cursor.load(ctx, MemKind::I32, promise, promises::VALUE);
        crate::slots::load_slot_value(cursor, ctx, boxed, 0, ty)
    } else {
        crate::slots::load_slot_value(cursor, ctx, promise, promises::VALUE, ty)
    }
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
    crate::memory::leave_roots(body, ctx);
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
