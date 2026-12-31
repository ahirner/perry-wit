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
    addr: Value,
    offset: u32,
    ty: TypeHandle,
    value: Value,
) -> Result<()> {
    let kind = slot_kind(body.ctx, ty)?;
    body.store(kind, addr, offset, value);
    Ok(())
}

/// Load the carriers of a `ty` slot at `addr + offset`.
pub(crate) fn load_slot_value(
    body: &mut Body<'_, '_>,
    addr: Value,
    offset: u32,
    ty: TypeHandle,
) -> Result<Value> {
    let kind = slot_kind(body.ctx, ty)?;
    Ok(body.load(kind, addr, offset))
}

/// Whether slot `index` of `array` holds an element rather than a hole.
pub(crate) fn array_slot_present(body: &mut Body<'_, '_>, array: Value, index: Value) -> Value {
    let present = body.i32_const(1);
    hole_byte(body, array, index, Some(present), |b, bit| {
        let hole = b.num(NumOpcode::I32And, vec![bit.byte, bit.mask]);
        Some(b.num(NumOpcode::I32Eqz, vec![hole]))
    })
    .unwrap_or(present)
}

/// Run `sparse` on the hole bit of `index` when `array` has a hole bitset
/// ([layout::HOLES]). The join receives `dense` without one, and otherwise what `sparse`
/// returns.
fn hole_byte<'s, 'e>(
    body: &mut Body<'s, 'e>,
    array: Value,
    index: Value,
    dense: Option<Value>,
    sparse: impl FnOnce(&mut Body<'s, 'e>, HoleBit) -> Option<Value>,
) -> Option<Value> {
    let holes = body.load(MemKind::I32, array, layout::HOLES);
    let none = body.num(NumOpcode::I32Eqz, vec![holes]);
    let storage = body.new_block(vec![]);
    let done = body.new_block(dense.iter().map(|v| v.get_type(body.ctx)).collect());
    body.cond_br(none, (done, dense.into_iter().collect()), (storage, vec![]));
    body.block = storage;
    let three = body.i32_const(3);
    let offset = body.num(NumOpcode::I32ShrU, vec![index, three]);
    let address = body.num(NumOpcode::I32Add, vec![holes, offset]);
    let byte = body.load(MemKind::I32U8, address, 0);
    let seven = body.i32_const(7);
    let shift = body.num(NumOpcode::I32And, vec![index, seven]);
    let one = body.i32_const(1);
    let mask = body.num(NumOpcode::I32Shl, vec![one, shift]);
    let result = sparse(
        body,
        HoleBit {
            address,
            byte,
            mask,
        },
    );
    body.br(done, result.into_iter().collect());
    body.block = done;
    dense.map(|_| done.deref(body.ctx).get_argument(0))
}

/// Element address and validity for `index` (f64 or i32) in an array of length `len`.
pub(crate) fn element_index(
    body: &mut Body<'_, '_>,
    index: Value,
    len: Value,
) -> Result<(Value, Value, Option<Value>)> {
    if index.get_type(body.ctx).deref(body.ctx).is::<FP64Type>() {
        let i = body.num(NumOpcode::I32TruncSatF64U, vec![index]);
        let back = body.num(NumOpcode::F64ConvertI32U, vec![i]);
        let integral = body.num(NumOpcode::F64Eq, vec![back, index]);
        let below = body.num(NumOpcode::I32LtU, vec![i, len]);
        let ok = body.num(NumOpcode::I32And, vec![integral, below]);
        Ok((i, ok, Some(integral)))
    } else {
        let ok = body.num(NumOpcode::I32LtU, vec![index, len]);
        Ok((index, ok, None))
    }
}

pub(crate) fn misses_elements(
    body: &mut Body<'_, '_>,
    index: Value,
    integral: Option<Value>,
) -> Value {
    let last = body.i32_const(layout::dense_indices().upper as u32 as i32);
    let beyond = body.num(NumOpcode::I32GtU, vec![index, last]);
    let Some(integral) = integral else {
        return beyond;
    };
    let fractional = body.num(NumOpcode::I32Eqz, vec![integral]);
    body.num(NumOpcode::I32Or, vec![beyond, fractional])
}

pub(crate) fn enter_property(
    body: &mut Body<'_, '_>,
    index: Value,
    integral: Option<Value>,
    element: Value,
) -> Ptr<BasicBlock> {
    let missed = misses_elements(body, index, integral);
    let property = body.new_block(vec![]);
    let done = body.new_block(vec![element.get_type(body.ctx)]);
    body.cond_br(missed, (property, vec![]), (done, vec![element]));
    body.block = property;
    done
}

pub(crate) fn slot_address(body: &mut Body<'_, '_>, data: Value, index: Value) -> Value {
    let shift = body.i32_const(layout::SLOT.trailing_zeros() as i32);
    let offset = body.num(NumOpcode::I32Shl, vec![index, shift]);
    body.num(NumOpcode::I32Add, vec![data, offset])
}

pub(crate) fn element_address(body: &mut Body<'_, '_>, array: Value, index: Value) -> Value {
    let data = body.load(MemKind::I32, array, layout::DATA);
    slot_address(body, data, index)
}

pub(crate) fn store_element(
    body: &mut Body<'_, '_>,
    array: Value,
    index: Value,
    element: TypeHandle,
    value: Value,
    sparse: bool,
) -> Result<()> {
    let address = element_address(body, array, index);
    store_slot_value(body, address, 0, element, value)?;
    if sparse {
        hole_byte(body, array, index, None, |b, bit| {
            let all = b.i32_const(-1);
            let keep = b.num(NumOpcode::I32Xor, vec![bit.mask, all]);
            let present = b.num(NumOpcode::I32And, vec![bit.byte, keep]);
            b.store(MemKind::I32U8, bit.address, 0, present);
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
    record: Value,
    field: &str,
) -> Result<RecordField> {
    let record = TypedHandle::<RecordType>::from_handle(record.get_type(body.ctx), body.ctx)
        .map_err(|_| Diagnostic::internal("expected a record"))?;
    body.state
        .record_layouts
        .get(body.ctx, record)?
        .field(body.ctx, field)
}

/// Initialize insertion order and, when needed, the retained JSON graph.
pub(crate) fn record_header(body: &mut Body<'_, '_>, object: Value, order: u32) {
    if body.state.retains_json {
        let zero = body.i32_const(0);
        body.store(MemKind::I32, object, record::JSON, zero);
    }
    let order = body.i32_const(order as i32);
    body.store(MemKind::I32, object, record::ORDER, order);
}
