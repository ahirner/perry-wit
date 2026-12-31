//! Records, arrays and variants: allocation, field and element access.
use crate::{
    emit::{Body, builder::exactly, memory, runtime::Runtime},
    records::*,
    repr::{Repr, optional_inner, repr},
    value::{exceptions, json, numeric, optional, sentinel, slots, variants},
};
use perry_abi::layout::{array as layout, variant};
use perry_mir::{
    Absent, AllocOp, ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayKeys, ArrayLenOp,
    ArrayNewOp, ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp,
    ConcatSegmentsOp, ErrorKind, FieldGetOp, FieldPresentOp, FieldSetOp, RecordType, VariantNewOp,
    VariantPayloadOp, VariantTagOp,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    builtin::types::FP64Type,
    context::{Context, Ptr},
    operation::Operation,
    r#type::{Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

pub(crate) fn array_concat(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    reuse: Option<perry_mir::ConcatReuseOp>,
) -> Result<()> {
    let element = slots::element_type(ctx, op.deref(ctx).get_result(0))?;
    let operands = body.operands(ctx, op)?;
    let references = body
        .cursor
        .i32_const(ctx, repr(ctx, element)?.elements() as i32);
    let reuse = reuse.map_or_else(Vec::new, |concat| concat.candidates(ctx).0);
    let value = if let &[left, right] = operands.as_slice() {
        let mask = reuse.iter().fold(0, |mask, index| mask | (1 << index));
        let reuse = body.cursor.i32_const(ctx, mask);
        body.runtime(
            ctx,
            Runtime::ArrayConcat,
            vec![left, right, references, reuse],
        )
    } else {
        // Collected sources are root slots, released after the call.
        let rooted = body.state.collectible;
        let sources = if rooted {
            memory::publish_roots(body, ctx, &operands)?
        } else {
            let size = body.cursor.i32_const(ctx, (operands.len() * 4) as i32);
            let sources = memory::alloc(body, ctx, size);
            for (index, value) in operands.iter().copied().enumerate() {
                body.cursor
                    .store(ctx, MemKind::I32, sources, index as u32 * 4, value);
            }
            sources
        };
        let count = body.cursor.i32_const(ctx, operands.len() as i32);
        let address = if reuse.is_empty() {
            0
        } else {
            body.state.data.words(reuse.iter().copied())
        };
        let candidates = body.cursor.i32_const(ctx, address as i32);
        let candidate_count = body.cursor.i32_const(ctx, reuse.len() as i32);
        let value = body.runtime(
            ctx,
            Runtime::ArrayConcatMany,
            vec![sources, count, references, candidates, candidate_count],
        );
        if rooted {
            memory::reset_roots(body, ctx, sources);
        }
        value
    };
    body.define(ctx, op, value);
    Ok(())
}

/// Lower a record, array, or variant operation, returning `false` for other operations.
pub(crate) fn aggregate_op(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<bool> {
    if let Some(variant) = Operation::get_op::<VariantNewOp>(op, ctx) {
        let payload = if op.deref(ctx).get_num_operands() == 0 {
            None
        } else {
            let ty = op.deref(ctx).get_operand(0).get_type(ctx);
            Some((ty, body.operand(ctx, op, 0)?))
        };
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let value = match payload {
            Some((member, value)) if repr(ctx, ty)? == Repr::VALUE_UNION => {
                variants::union_new(body, ctx, member, value)?
            }
            payload => variants::variant_new(body, ctx, &variant.tag(ctx), payload)?,
        };
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<VariantTagOp>(op, ctx).is_some() {
        let object = body.operand(ctx, op, 0)?;
        let ty = op.deref(ctx).get_operand(0).get_type(ctx);
        let value = if repr(ctx, ty)? == Repr::VALUE_UNION {
            variants::union_type_name(body, ctx, ty, object)?
        } else {
            body.cursor.load(ctx, MemKind::I32, object, variant::TAG)
        };
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<VariantPayloadOp>(op, ctx).is_some() {
        let object = body.operand(ctx, op, 0)?;
        let ty = op.deref(ctx).get_operand(0).get_type(ctx);
        let result = op.deref(ctx).get_result(0).get_type(ctx);
        let value = if repr(ctx, ty)? == Repr::VALUE_UNION {
            variants::union_member(body, ctx, ty, object, result)?
        } else {
            variants::variant_payload(body, ctx, ty, object, result)?
        };
        body.define(ctx, op, value);
        return Ok(true);
    }
    if let Some(allocation) = Operation::get_op::<AllocOp>(op, ctx) {
        let record_ty = op.deref(ctx).get_result(0).get_type(ctx);
        let record = TypedHandle::<RecordType>::from_handle(record_ty, ctx)
            .map_err(|_| Diagnostic::internal("expected a record"))?;
        let layout = body.state.record_layouts.get(ctx, record)?;
        let object = memory::allocate_record(body, ctx, op, layout)?;
        let count = layout.fields.len();
        let order = match &allocation.get_attr_perry_field_order(ctx) {
            Some(order) => slots::record_order(body, count, order.0.iter().copied()),
            None => slots::record_order(body, count, 0..count as u32),
        };
        slots::record_header(body, ctx, object, order);
        for field in layout.fields.values() {
            let operand = op.deref(ctx).get_operand(field.index as usize);
            let value = body.mapped(ctx, operand)?;
            slots::store_slot_value(body, ctx, object, field.offset, field.ty, value)?;
        }
        body.define(ctx, op, object);
        return Ok(true);
    }
    if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) {
        let record = op.deref(ctx).get_operand(0);
        let RecordField { offset, ty, .. } = slots::field_slot(body, ctx, record, &get.field(ctx))?;
        let object = body.mapped(ctx, record)?;
        let value = slots::load_slot_value(body, ctx, object, offset, ty)?;
        let value = optional::read_slot(body, ctx, ty, value)?;
        body.define(ctx, op, value);
        return Ok(true);
    }
    if let Some(present) = Operation::get_op::<FieldPresentOp>(op, ctx) {
        let record = op.deref(ctx).get_operand(0);
        let RecordField { offset, ty, .. } =
            slots::field_slot(body, ctx, record, &present.field(ctx))?;
        let value = if perry_mir::admits_undefined(ctx, ty) {
            let object = body.mapped(ctx, record)?;
            let unpacked = slots::load_slot_value(body, ctx, object, offset, ty)?;
            let omitted = sentinel::is_sentinel(body, ctx, unpacked, ty, Absent::Omitted)?;
            body.cursor.num(ctx, NumOpcode::I32Eqz, vec![omitted])
        } else {
            body.cursor.i32_const(ctx, 1)
        };
        body.define(ctx, op, value);
        return Ok(true);
    }
    if let Some(set) = Operation::get_op::<FieldSetOp>(op, ctx) {
        let record = op.deref(ctx).get_operand(0);
        let val_opd = op.deref(ctx).get_operand(1);
        let RecordField { offset, ty, .. } = slots::field_slot(body, ctx, record, &set.field(ctx))?;
        let object = body.mapped(ctx, record)?;
        let value = body.mapped(ctx, val_opd)?;
        if set.updates_order(ctx) {
            let (table, count) = json::json_field_table(body, ctx, record.get_type(ctx))?;
            let table = body.cursor.i32_const(ctx, table as i32);
            let count = body.cursor.i32_const(ctx, count as i32);
            let key = body.state.data.string(&set.field(ctx));
            let key = body.cursor.i32_const(ctx, key as i32);
            let present = if perry_mir::admits_undefined(ctx, ty) {
                let omitted = sentinel::is_sentinel(body, ctx, value, ty, Absent::Omitted)?;
                body.cursor.num(ctx, NumOpcode::I32Eqz, vec![omitted])
            } else {
                body.cursor.i32_const(ctx, 1)
            };
            body.runtime_void(
                ctx,
                Runtime::StdJsonRecordField,
                vec![object, table, count, key, present],
            );
        }
        slots::store_slot_value(body, ctx, object, offset, ty, value)?;
        return Ok(true);
    }
    if Operation::get_op::<ArrayNewOp>(op, ctx).is_some() {
        let element = slots::element_type(ctx, op.deref(ctx).get_result(0))?;
        let count = op.deref(ctx).get_num_operands();
        let capacity = body.cursor.i32_const(ctx, count as i32);
        let array = memory::new_array(body, ctx, capacity, element)?;
        if count > 0 {
            let mut slots = Vec::with_capacity(count);
            for index in 0..count {
                let operand = op.deref(ctx).get_operand(index);
                slots.push(body.mapped(ctx, operand)?);
            }
            let data = body.cursor.load(ctx, MemKind::I32, array, layout::DATA);
            for (index, slot) in slots.into_iter().enumerate() {
                slots::store_slot_value(
                    body,
                    ctx,
                    data,
                    layout::SLOT * index as u32,
                    element,
                    slot,
                )?;
            }
            let len = body.cursor.i32_const(ctx, count as i32);
            body.cursor
                .store(ctx, MemKind::I32, array, layout::LEN, len);
        }
        body.define(ctx, op, array);
        return Ok(true);
    }
    if Operation::get_op::<ArrayLenOp>(op, ctx).is_some() {
        let array = body.operand(ctx, op, 0)?;
        let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
        body.define(ctx, op, len);
        return Ok(true);
    }
    if Operation::is_op::<perry_mir::ArrayIsDenseOp>(op, ctx) {
        let operand = op.deref(ctx).get_operand(0);
        let dense = if body.state.program_facts.array_is_dense(ctx, operand) {
            body.cursor.i32_const(ctx, 1)
        } else {
            let array = body.mapped(ctx, operand)?;
            let holes = body.cursor.load(ctx, MemKind::I32, array, layout::HOLES);
            body.cursor.num(ctx, NumOpcode::I32Eqz, vec![holes])
        };
        body.define(ctx, op, dense);
        return Ok(true);
    }
    if Operation::get_op::<ArrayTruncateOp>(op, ctx).is_some() {
        let [array, len] = exactly(body.operands(ctx, op)?)?;
        body.cursor
            .store(ctx, MemKind::I32, array, layout::LEN, len);
        return Ok(true);
    }
    if Operation::is_op::<perry_mir::CallableEnvironmentOp>(op, ctx) {
        let function = body.operand(ctx, op, 0)?;
        let environment = body.cursor.load(
            ctx,
            MemKind::I32,
            function,
            perry_abi::json::function::ENVIRONMENT as u32,
        );
        body.define(ctx, op, environment);
        return Ok(true);
    }
    if let Some(meta_op) = Operation::get_op::<perry_mir::InstallCallableMetaOp>(op, ctx) {
        let words: Vec<_> = {
            let meta = meta_op
                .get_attr_perry_callable_meta(ctx)
                .ok_or_else(|| Diagnostic::internal("missing callable metadata table"))?;
            meta.0
                .iter()
                .flat_map(|entry| {
                    let name = entry
                        .name
                        .as_ref()
                        .map_or(0, |name| body.state.data.string(name.as_str()));
                    [entry.length, name]
                })
                .collect()
        };
        let table = body.state.data.words(words);
        let table = body.cursor.i32_const(ctx, table as i32);
        body.runtime_void(ctx, Runtime::StdJsonInstallFunctionMeta, vec![table]);
        return Ok(true);
    }
    if Operation::get_op::<ConcatSegmentsOp>(op, ctx).is_some() {
        let element = slots::element_type(ctx, op.deref(ctx).get_result(0))?;
        let sources = body.operand(ctx, op, 0)?;
        let references = body
            .cursor
            .i32_const(ctx, repr(ctx, element)?.elements() as i32);
        let value = body.runtime(ctx, Runtime::ArrayConcatSegments, vec![sources, references]);
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<ArrayExtendOp>(op, ctx).is_some() {
        let element = slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let [array, items] = exactly(body.operands(ctx, op)?)?;
        let references = body
            .cursor
            .i32_const(ctx, repr(ctx, element)?.elements() as i32);
        body.runtime_void(ctx, Runtime::ArrayExtend, vec![array, items, references]);
        return Ok(true);
    }
    if Operation::is_op::<ArrayHoleOp>(op, ctx) {
        let element = slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let [array, mut index] = exactly(body.operands(ctx, op)?)?;
        if index.get_type(ctx).deref(ctx).is::<FP64Type>() {
            index = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![index]);
        }
        let kind = body
            .cursor
            .i32_const(ctx, repr(ctx, element)?.elements() as i32);
        body.runtime_void(ctx, Runtime::ArrayHole, vec![array, index, kind]);
        return Ok(true);
    }
    if perry_mir::is_any::<(ArrayGetOp, ArrayPresentOp)>(ctx, op) {
        // Branch-free: read slot 0 when out of range (capacity is never 0), then select.
        let element = slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let [array, index] = exactly(body.operands(ctx, op)?)?;
        let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
        let (i, ok, integral) = slots::element_index(body, ctx, index, len)?;
        let array_operand = op.deref(ctx).get_operand(0);
        let properties = body
            .state
            .program_facts
            .may_hold_properties(ctx, array_operand);
        let zero = body.cursor.i32_const(ctx, 0);
        let slot = body.cursor.select(ctx, ok, i, zero);
        let ok = if !body
            .state
            .program_facts
            .array_is_dense(ctx, op.deref(ctx).get_operand(0))
        {
            let present = slots::array_slot_present(body, ctx, array, slot);
            body.cursor.num(ctx, NumOpcode::I32And, vec![ok, present])
        } else {
            ok
        };
        if Operation::is_op::<ArrayPresentOp>(op, ctx) {
            let present = if properties {
                let done = slots::enter_property(body, ctx, i, integral, ok);
                let key = number_key(body, ctx, op, index)?;
                let present = body.runtime(ctx, Runtime::StdArrayHasProperty, vec![array, key]);
                body.cursor.join_value(ctx, done, present)
            } else {
                ok
            };
            body.define(ctx, op, present);
            return Ok(true);
        }
        let address = slots::element_address(body, ctx, array, slot);
        let loaded = slots::load_slot_value(body, ctx, address, 0, element)?;
        let target = op.deref(ctx).get_result(0).get_type(ctx);
        if optional_inner(ctx, element).is_some() {
            optional::check_optional_cast(body, ctx, loaded, element, target)?;
        }
        let undefined = sentinel::absent_value(body, ctx, target, Absent::Undefined)?;
        let mut value = body.cursor.select(ctx, ok, loaded, undefined);
        if properties {
            let done = slots::enter_property(body, ctx, i, integral, value);
            let key = number_key(body, ctx, op, index)?;
            let schema = json::layout_descriptor(body, ctx, target)?;
            let schema = body.cursor.i32_const(ctx, schema as i32);
            let bits = body.runtime(ctx, Runtime::StdArrayGetProperty, vec![array, key, schema]);
            let stored = body.cursor.repack_bits(ctx, bits, value.get_type(ctx));
            value = body.cursor.join_value(ctx, done, stored);
        }
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<ArrayAtOp>(op, ctx).is_some() {
        let element = slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let [array, index] = exactly(body.operands(ctx, op)?)?;
        let address = slots::element_address(body, ctx, array, index);
        let value = slots::load_slot_value(body, ctx, address, 0, element)?;
        body.define(ctx, op, value);
        return Ok(true);
    }
    if perry_mir::is_any::<(ArrayPushOp, ArrayStoreOp, ArraySetOp)>(ctx, op) {
        let array_operand = op.deref(ctx).get_operand(0);
        let element = slots::element_type(ctx, array_operand)?;
        let array = body.mapped(ctx, array_operand)?;
        let sparse = !body.state.program_facts.array_is_dense(ctx, array_operand);
        let append = Operation::is_op::<ArrayPushOp>(op, ctx);
        let stored = op.deref(ctx).get_operand(if append { 1 } else { 2 });
        let value = body.mapped(ctx, stored)?;
        if append {
            push(body, ctx, op, array, value, sparse)?;
        } else {
            let mut index = body.operand(ctx, op, 1)?;
            let mut done = None;
            if let Some(store) = Operation::get_op::<ArraySetOp>(op, ctx) {
                let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
                let (i, _, integral) = slots::element_index(body, ctx, index, len)?;
                match store.keys(ctx) {
                    ArrayKeys::Elements => {}
                    ArrayKeys::Indices => {
                        let missed = slots::misses_elements(body, ctx, i, integral);
                        exceptions::throw_if(body, ctx, missed, ErrorKind::RangeError);
                    }
                    ArrayKeys::Numbers => {
                        let missed = slots::misses_elements(body, ctx, i, integral);
                        let elements = body.cursor.enter_if(ctx, missed);
                        memory::collect_when_due(body, ctx, op);
                        let key = number_key(body, ctx, op, index)?;
                        let bits = json::json_bits(body, ctx, element, value);
                        let schema = json::layout_descriptor(body, ctx, element)?;
                        let schema = body.cursor.i32_const(ctx, schema as i32);
                        let property = vec![array, key, bits, schema];
                        body.runtime_void(ctx, Runtime::StdArraySetProperty, property);
                        let status = body.runtime(ctx, Runtime::Status, vec![]);
                        exceptions::throw_status_if(body, ctx, status, status);
                        let end = body.cursor.new_block(ctx, vec![]);
                        body.cursor.br(ctx, end, vec![]);
                        body.cursor.block = elements;
                        done = Some(end);
                    }
                }
                let outside = body.cursor.num(ctx, NumOpcode::I32GeU, vec![i, len]);
                let write = body.cursor.enter_if(ctx, outside);
                memory::collect_when_due(body, ctx, op);
                let kind = body
                    .cursor
                    .i32_const(ctx, repr(ctx, element)?.elements() as i32);
                body.runtime_void(ctx, Runtime::ArrayExtendIndex, vec![array, i, kind]);
                body.cursor.br(ctx, write, vec![]);
                body.cursor.block = write;
                index = i;
            }
            slots::store_element(body, ctx, array, index, element, value, sparse)?;
            if let Some(done) = done {
                body.cursor.br(ctx, done, vec![]);
                body.cursor.block = done;
            }
        }
        return Ok(true);
    }
    Ok(false)
}

fn number_key(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    index: Value,
) -> Result<Value> {
    let source = op.deref(ctx).get_operand(1).get_type(ctx);
    numeric::numeric_cast(body, ctx, index, source, FP64Type::get(ctx).into())
}

/// Append `value` to `array`, growing it through the runtime when full.
fn push(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    array: Value,
    value: Value,
    sparse: bool,
) -> Result<()> {
    let element = slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
    let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
    let cap = body.cursor.load(ctx, MemKind::I32, array, layout::CAP);
    let full = body.cursor.num(ctx, NumOpcode::I32Eq, vec![len, cap]);
    let write = body.cursor.enter_if(ctx, full);
    memory::collect_when_due(body, ctx, op);
    let elem_kind = repr(ctx, element)?.elements();
    if body.state.collectible {
        let references = body.cursor.i32_const(ctx, elem_kind as i32);
        body.runtime_void(ctx, Runtime::ArrayGrowCollectible, vec![array, references]);
    } else {
        body.runtime_void(ctx, Runtime::ArrayGrow, vec![array]);
    }
    body.cursor.br(ctx, write, vec![]);
    body.cursor.block = write;
    slots::store_element(body, ctx, array, len, element, value, sparse)?;
    let one = body.cursor.i32_const(ctx, 1);
    let next = body.cursor.num(ctx, NumOpcode::I32Add, vec![len, one]);
    body.cursor
        .store(ctx, MemKind::I32, array, layout::LEN, next);
    Ok(())
}
