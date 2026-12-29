//! Addressing and carrier operations on physical slots.
use crate::builder::Cursor;
use crate::image::ModuleState;
use crate::records::RecordField;
use crate::{
    body::Body,
    repr::{Carriers, repr, slot_kind},
    runtime::Runtime,
    values::is_numeric_type,
};
use perry_abi::layout::{array as layout, descriptor, record};
use perry_mir::{ArrayType, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    builtin::types::FP64Type,
    context::Context,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// The byte holding an element's hole bit, and the bit's mask within it.
pub(crate) struct HoleBit {
    address: Value,
    byte: Value,
    mask: Value,
}

/// Store `value` into a `ty` slot at `addr + offset`.
pub(crate) fn store_slot_value(
    cursor: &mut Cursor,
    ctx: &mut Context,
    addr: Value,
    offset: u32,
    ty: TypeHandle,
    value: Carriers<Value>,
) -> Result<()> {
    match value {
        Carriers::Scalar(v) => {
            let kind = slot_kind(ctx, ty)?;
            cursor.store(ctx, kind, addr, offset, v);
        }
        Carriers::Numeric { tag, payload } => {
            cursor.store(ctx, MemKind::I32, addr, offset + descriptor::VALUE_TAG, tag);
            cursor.store(
                ctx,
                MemKind::I64,
                addr,
                offset + descriptor::VALUE_BITS,
                payload,
            );
        }
    }
    Ok(())
}

/// Load the carriers of a `ty` slot at `addr + offset`.
pub(crate) fn load_slot_value(
    cursor: &mut Cursor,
    ctx: &mut Context,
    addr: Value,
    offset: u32,
    ty: TypeHandle,
) -> Result<Carriers<Value>> {
    if is_numeric_type(ctx, ty) {
        let tag = cursor.load(ctx, MemKind::I32, addr, offset + descriptor::VALUE_TAG);
        let payload = cursor.load(ctx, MemKind::I64, addr, offset + descriptor::VALUE_BITS);
        Ok(Carriers::Numeric { tag, payload })
    } else {
        let kind = slot_kind(ctx, ty)?;
        let raw = cursor.load(ctx, kind, addr, offset);
        Ok(Carriers::Scalar(raw))
    }
}

pub(crate) fn select_carriers(
    cursor: &mut Cursor,
    ctx: &mut Context,
    cond: Value,
    a: Carriers<Value>,
    b: Carriers<Value>,
) -> Result<Carriers<Value>> {
    Ok(a.zip(b)?.map(|(av, bv)| cursor.select(ctx, cond, av, bv)))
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
fn hole_byte(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    array: Value,
    index: Value,
    dense: Option<Value>,
    sparse: impl FnOnce(&mut Body<'_, '_>, &mut Context, HoleBit) -> Option<Value>,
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
    cursor: &mut Cursor,
    ctx: &mut Context,
    index: Value,
    len: Value,
) -> Result<(Value, Value, Option<Value>)> {
    if index.get_type(ctx).deref(ctx).is::<FP64Type>() {
        let i = cursor.num(ctx, NumOpcode::I32TruncSatF64U, vec![index]);
        let back = cursor.num(ctx, NumOpcode::F64ConvertI32U, vec![i]);
        let integral = cursor.num(ctx, NumOpcode::F64Eq, vec![back, index]);
        let below = cursor.num(ctx, NumOpcode::I32LtU, vec![i, len]);
        let ok = cursor.num(ctx, NumOpcode::I32And, vec![integral, below]);
        Ok((i, ok, Some(integral)))
    } else {
        let ok = cursor.num(ctx, NumOpcode::I32LtU, vec![index, len]);
        Ok((index, ok, None))
    }
}

/// Address of element `index` in array storage `data` holding `element` slots.
pub(crate) fn slot_address(
    cursor: &mut Cursor,
    ctx: &mut Context,
    data: Value,
    index: Value,
    element: TypeHandle,
) -> Result<Value> {
    let shift = cursor.i32_const(
        ctx,
        repr(ctx, element)?.elements().stride().trailing_zeros() as i32,
    );
    let offset = cursor.num(ctx, NumOpcode::I32Shl, vec![index, shift]);
    Ok(cursor.num(ctx, NumOpcode::I32Add, vec![data, offset]))
}

/// Append `value` to `array`, growing it through the runtime when full.
pub(crate) fn push_element(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    array: Value,
    value: Carriers<Value>,
    element: TypeHandle,
    sparse: bool,
) -> Result<()> {
    let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
    let cap = body.cursor.load(ctx, MemKind::I32, array, layout::CAP);
    let full = body.cursor.num(ctx, NumOpcode::I32Eq, vec![len, cap]);
    let write = body.cursor.enter_if(ctx, full);
    let elem_kind = repr(ctx, element)?.elements();
    if body.state.collectible {
        let references = body.cursor.i32_const(ctx, elem_kind as i32);
        body.runtime_void(ctx, Runtime::ArrayGrowCollectible, vec![array, references]);
    } else if elem_kind == layout::Elements::Numeric {
        let references = body.cursor.i32_const(ctx, elem_kind as i32);
        body.runtime_void(ctx, Runtime::ArrayGrowTyped, vec![array, references]);
    } else {
        body.runtime_void(ctx, Runtime::ArrayGrow, vec![array]);
    }
    body.cursor.br(ctx, write, vec![]);
    body.cursor.block = write;
    store_element(body, ctx, array, len, element, value, sparse)?;
    let one = body.cursor.i32_const(ctx, 1);
    let next = body.cursor.num(ctx, NumOpcode::I32Add, vec![len, one]);
    body.cursor
        .store(ctx, MemKind::I32, array, layout::LEN, next);
    Ok(())
}

/// Address of element `index` of `array`, whose storage holds `element` slots.
pub(crate) fn element_address(
    cursor: &mut Cursor,
    ctx: &mut Context,
    array: Value,
    index: Value,
    element: TypeHandle,
) -> Result<Value> {
    let data = cursor.load(ctx, MemKind::I32, array, layout::DATA);
    slot_address(cursor, ctx, data, index, element)
}

pub(crate) fn store_element(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    array: Value,
    index: Value,
    element: TypeHandle,
    value: Carriers<Value>,
    sparse: bool,
) -> Result<()> {
    let address = element_address(&mut body.cursor, ctx, array, index, element)?;
    store_slot_value(&mut body.cursor, ctx, address, 0, element, value)?;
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
    state: &mut ModuleState<'_>,
    ctx: &Context,
    record: Value,
    field: &str,
) -> Result<RecordField> {
    let record = TypedHandle::<RecordType>::from_handle(record.get_type(ctx), ctx)
        .map_err(|_| Diagnostic::internal("expected a record"))?;
    state.record_layouts.get(ctx, record)?.field(ctx, field)
}

/// Encode static insertion order before emitting operations into the context.
pub(crate) fn record_order(
    state: &mut ModuleState<'_>,
    count: usize,
    order: Option<&[u32]>,
) -> u32 {
    let length = order.map_or(count, <[_]>::len);
    let fields = (0..length).map(|index| order.map_or(index as u32, |order| order[index]));
    if count <= perry_abi::json::PACKED_FIELDS {
        fields.fold(0, perry_abi::json::append_field)
    } else {
        state
            .data
            .words(std::iter::once(length as u32).chain(fields))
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

pub(crate) fn read_slot(
    cursor: &mut Cursor,
    ctx: &mut Context,
    ty: TypeHandle,
    value: Carriers<Value>,
) -> Result<Carriers<Value>> {
    use perry_abi::layout::descriptor::Absent;
    if !perry_mir::admits_undefined(ctx, ty) {
        return Ok(value);
    }
    let omitted = crate::sentinel::is_sentinel(cursor, ctx, value, ty, Absent::Omitted)?;
    let undefined = crate::sentinel::absent_value(cursor, ctx, ty, Absent::Undefined)?;
    select_carriers(cursor, ctx, omitted, undefined, value)
}
