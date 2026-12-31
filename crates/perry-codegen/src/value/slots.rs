//! Access to fields and array elements.

use crate::{emit::Body, records::*, repr::slot_kind};
use perry_abi::layout::{array as layout, record};
use perry_mir::{ArrayType, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    basic_block::BasicBlock,
    builtin::types::FP64Type,
    context::{Context, Ptr},
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// The byte holding an element's hole bit, and the bit's mask within it.
struct HoleBit {
    address: Value,
    byte: Value,
    mask: Value,
}

/// Store `value` into a `ty` slot at `addr + offset`.
pub(crate) fn store_slot_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    addr: Value,
    offset: u32,
    ty: TypeHandle,
    value: Value,
) -> Result<()> {
    let kind = slot_kind(ctx, ty)?;
    body.cursor.store(ctx, kind, addr, offset, value);
    Ok(())
}

/// Load the carriers of a `ty` slot at `addr + offset`.
pub(crate) fn load_slot_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    addr: Value,
    offset: u32,
    ty: TypeHandle,
) -> Result<Value> {
    let kind = slot_kind(ctx, ty)?;
    Ok(body.cursor.load(ctx, kind, addr, offset))
}

/// Whether slot `index` of `array` holds an element rather than a hole.
pub(crate) fn array_slot_present(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    array: Value,
    index: Value,
) -> Value {
    let present = body.cursor.i32_const(ctx, 1);
    hole_byte(body, ctx, array, index, Some(present), |b, ctx, bit| {
        let hole = b
            .cursor
            .num(ctx, NumOpcode::I32And, vec![bit.byte, bit.mask]);
        Some(b.cursor.num(ctx, NumOpcode::I32Eqz, vec![hole]))
    })
    .unwrap_or(present)
}

/// Run `sparse` on the hole bit of `index` when `array` has a hole bitset
/// ([layout::HOLES]). The join receives `dense` without one, and otherwise what `sparse`
/// returns.
fn hole_byte<'s, 'e>(
    body: &mut Body<'s, 'e>,
    ctx: &mut Context,
    array: Value,
    index: Value,
    dense: Option<Value>,
    sparse: impl FnOnce(&mut Body<'s, 'e>, &mut Context, HoleBit) -> Option<Value>,
) -> Option<Value> {
    let holes = body.cursor.load(ctx, MemKind::I32, array, layout::HOLES);
    let none = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![holes]);
    let storage = body.cursor.new_block(ctx, vec![]);
    let done = body
        .cursor
        .new_block(ctx, dense.iter().map(|v| v.get_type(ctx)).collect());
    body.cursor.cond_br(
        ctx,
        none,
        (done, dense.into_iter().collect()),
        (storage, vec![]),
    );
    body.cursor.block = storage;
    let three = body.cursor.i32_const(ctx, 3);
    let offset = body.cursor.num(ctx, NumOpcode::I32ShrU, vec![index, three]);
    let address = body.cursor.num(ctx, NumOpcode::I32Add, vec![holes, offset]);
    let byte = body.cursor.load(ctx, MemKind::I32U8, address, 0);
    let seven = body.cursor.i32_const(ctx, 7);
    let shift = body.cursor.num(ctx, NumOpcode::I32And, vec![index, seven]);
    let one = body.cursor.i32_const(ctx, 1);
    let mask = body.cursor.num(ctx, NumOpcode::I32Shl, vec![one, shift]);
    let result = sparse(
        body,
        ctx,
        HoleBit {
            address,
            byte,
            mask,
        },
    );
    body.cursor.br(ctx, done, result.into_iter().collect());
    body.cursor.block = done;
    dense.map(|_| done.deref(ctx).get_argument(0))
}

/// Element address and validity for `index` (f64 or i32) in an array of length `len`.
pub(crate) fn element_index(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    index: Value,
    len: Value,
) -> Result<(Value, Value, Option<Value>)> {
    if index.get_type(ctx).deref(ctx).is::<FP64Type>() {
        let i = body
            .cursor
            .num(ctx, NumOpcode::I32TruncSatF64U, vec![index]);
        let back = body.cursor.num(ctx, NumOpcode::F64ConvertI32U, vec![i]);
        let integral = body.cursor.num(ctx, NumOpcode::F64Eq, vec![back, index]);
        let below = body.cursor.num(ctx, NumOpcode::I32LtU, vec![i, len]);
        let ok = body
            .cursor
            .num(ctx, NumOpcode::I32And, vec![integral, below]);
        Ok((i, ok, Some(integral)))
    } else {
        let ok = body.cursor.num(ctx, NumOpcode::I32LtU, vec![index, len]);
        Ok((index, ok, None))
    }
}

pub(crate) fn misses_elements(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    index: Value,
    integral: Option<Value>,
) -> Value {
    let last = body
        .cursor
        .i32_const(ctx, layout::dense_indices().upper as u32 as i32);
    let beyond = body.cursor.num(ctx, NumOpcode::I32GtU, vec![index, last]);
    let Some(integral) = integral else {
        return beyond;
    };
    let fractional = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![integral]);
    body.cursor
        .num(ctx, NumOpcode::I32Or, vec![beyond, fractional])
}

pub(crate) fn enter_property(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    index: Value,
    integral: Option<Value>,
    element: Value,
) -> Ptr<BasicBlock> {
    let missed = misses_elements(body, ctx, index, integral);
    let property = body.cursor.new_block(ctx, vec![]);
    let done = body.cursor.new_block(ctx, vec![element.get_type(ctx)]);
    body.cursor
        .cond_br(ctx, missed, (property, vec![]), (done, vec![element]));
    body.cursor.block = property;
    done
}

pub(crate) fn slot_address(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    data: Value,
    index: Value,
) -> Value {
    let shift = body
        .cursor
        .i32_const(ctx, layout::SLOT.trailing_zeros() as i32);
    let offset = body.cursor.num(ctx, NumOpcode::I32Shl, vec![index, shift]);
    body.cursor.num(ctx, NumOpcode::I32Add, vec![data, offset])
}

pub(crate) fn element_address(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    array: Value,
    index: Value,
) -> Value {
    let data = body.cursor.load(ctx, MemKind::I32, array, layout::DATA);
    slot_address(body, ctx, data, index)
}

pub(crate) fn store_element(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    array: Value,
    index: Value,
    element: TypeHandle,
    value: Value,
    sparse: bool,
) -> Result<()> {
    let address = element_address(body, ctx, array, index);
    store_slot_value(body, ctx, address, 0, element, value)?;
    if sparse {
        hole_byte(body, ctx, array, index, None, |b, ctx, bit| {
            let all = b.cursor.i32_const(ctx, -1);
            let keep = b.cursor.num(ctx, NumOpcode::I32Xor, vec![bit.mask, all]);
            let present = b.cursor.num(ctx, NumOpcode::I32And, vec![bit.byte, keep]);
            b.cursor.store(ctx, MemKind::I32U8, bit.address, 0, present);
            None
        });
    }
    Ok(())
}

pub(crate) fn element_type(ctx: &Context, array: Value) -> Result<TypeHandle> {
    let ty = TypedHandle::<ArrayType>::from_handle(array.get_type(ctx), ctx)
        .map_err(|_| Diagnostic::internal("expected an array"))?;
    Ok(ty.deref(ctx).element())
}

pub(crate) fn field_slot(
    body: &mut Body<'_, '_>,
    ctx: &Context,
    record: Value,
    field: &str,
) -> Result<RecordField> {
    let record = TypedHandle::<RecordType>::from_handle(record.get_type(ctx), ctx)
        .map_err(|_| Diagnostic::internal("expected a record"))?;
    body.state
        .record_layouts
        .get(ctx, record)?
        .field(ctx, field)
}

/// Encode static insertion order before emitting operations into the context.
pub(crate) fn record_order(
    body: &mut Body<'_, '_>,
    count: usize,
    order: impl ExactSizeIterator<Item = u32>,
) -> u32 {
    if count <= perry_abi::json::PACKED_FIELDS {
        order.fold(0, perry_abi::json::append_field)
    } else {
        let length = order.len() as u32;
        body.state.data.words(std::iter::once(length).chain(order))
    }
}

/// Initialize insertion order and, when needed, the retained JSON graph.
pub(crate) fn record_header(body: &mut Body<'_, '_>, ctx: &mut Context, object: Value, order: u32) {
    if body.state.retains_json {
        let zero = body.cursor.i32_const(ctx, 0);
        body.cursor
            .store(ctx, MemKind::I32, object, record::JSON, zero);
    }
    let order = body.cursor.i32_const(ctx, order as i32);
    body.cursor
        .store(ctx, MemKind::I32, object, record::ORDER, order);
}
