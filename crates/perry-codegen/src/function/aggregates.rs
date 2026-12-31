//! Records, arrays and variants: allocation, field and element access.
use crate::{
    emit::{Body, exactly, memory, runtime::Runtime},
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
    context::Ptr,
    operation::Operation,
    r#type::{Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

pub(crate) fn array_concat(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    reuse: Option<perry_mir::ConcatReuseOp>,
) -> Result<()> {
    let element = slots::element_type(body.ctx, op.deref(body.ctx).get_result(0))?;
    let operands = body.operands(op)?;
    let references = body.i32_const(repr(body.ctx, element)?.elements() as i32);
    let reuse = reuse.map_or_else(Vec::new, |concat| concat.candidates(body.ctx).0);
    let value = if let &[left, right] = operands.as_slice() {
        let mask = reuse.iter().fold(0, |mask, index| mask | (1 << index));
        let reuse = body.i32_const(mask);
        body.runtime(Runtime::ArrayConcat, vec![left, right, references, reuse])
    } else {
        // Collected sources are root slots, released after the call.
        let rooted = body.state.collectible;
        let sources = if rooted {
            memory::publish_roots(body, &operands)?
        } else {
            let size = body.i32_const((operands.len() * 4) as i32);
            let sources = memory::alloc(body, size);
            for (index, value) in operands.iter().copied().enumerate() {
                body.store(MemKind::I32, sources, index as u32 * 4, value);
            }
            sources
        };
        let count = body.i32_const(operands.len() as i32);
        let address = if reuse.is_empty() {
            0
        } else {
            body.state.data.words(reuse.iter().copied())
        };
        let candidates = body.i32_const(address as i32);
        let candidate_count = body.i32_const(reuse.len() as i32);
        let value = body.runtime(
            Runtime::ArrayConcatMany,
            vec![sources, count, references, candidates, candidate_count],
        );
        if rooted {
            memory::reset_roots(body, sources);
        }
        value
    };
    body.define(op, value);
    Ok(())
}

/// Lower a record, array, or variant operation, returning `false` for other operations.
pub(crate) fn aggregate_op(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<bool> {
    if let Some(variant) = Operation::get_op::<VariantNewOp>(op, body.ctx) {
        let payload = if op.deref(body.ctx).get_num_operands() == 0 {
            None
        } else {
            let ty = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
            Some((ty, body.operand(op, 0)?))
        };
        let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let value = match payload {
            Some((member, value)) if repr(body.ctx, ty)? == Repr::VALUE_UNION => {
                variants::union_new(body, member, value)?
            }
            payload => variants::variant_new(body, &variant.tag(body.ctx), payload)?,
        };
        body.define(op, value);
        return Ok(true);
    }
    if Operation::get_op::<VariantTagOp>(op, body.ctx).is_some() {
        let object = body.operand(op, 0)?;
        let ty = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
        let value = if repr(body.ctx, ty)? == Repr::VALUE_UNION {
            variants::union_type_name(body, ty, object)?
        } else {
            body.load(MemKind::I32, object, variant::TAG)
        };
        body.define(op, value);
        return Ok(true);
    }
    if Operation::get_op::<VariantPayloadOp>(op, body.ctx).is_some() {
        let object = body.operand(op, 0)?;
        let ty = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
        let result = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let value = if repr(body.ctx, ty)? == Repr::VALUE_UNION {
            variants::union_member(body, ty, object, result)?
        } else {
            variants::variant_payload(body, ty, object, result)?
        };
        body.define(op, value);
        return Ok(true);
    }
    if let Some(allocation) = Operation::get_op::<AllocOp>(op, body.ctx) {
        let record_ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let record = TypedHandle::<RecordType>::from_handle(record_ty, body.ctx)
            .map_err(|_| Diagnostic::internal("expected a record"))?;
        let layout = body.state.record_layouts.get(body.ctx, record)?;
        let object = memory::allocate_record(body, op, layout)?;
        let count = layout.fields.len();
        let order = match &allocation.get_attr_perry_field_order(body.ctx) {
            Some(order) => body.state.data.record_order(count, order.0.iter().copied()),
            None => body.state.data.record_order(count, 0..count as u32),
        };
        slots::record_header(body, object, order);
        for field in layout.fields.values() {
            let operand = op.deref(body.ctx).get_operand(field.index as usize);
            let value = body.mapped(operand)?;
            slots::store_slot_value(body, object, field.offset, field.ty, value)?;
        }
        body.define(op, object);
        return Ok(true);
    }
    if let Some(get) = Operation::get_op::<FieldGetOp>(op, body.ctx) {
        let record = op.deref(body.ctx).get_operand(0);
        let RecordField { offset, ty, .. } = slots::field_slot(body, record, &get.field(body.ctx))?;
        let object = body.mapped(record)?;
        let value = slots::load_slot_value(body, object, offset, ty)?;
        let value = optional::read_slot(body, ty, value)?;
        body.define(op, value);
        return Ok(true);
    }
    if let Some(present) = Operation::get_op::<FieldPresentOp>(op, body.ctx) {
        let record = op.deref(body.ctx).get_operand(0);
        let RecordField { offset, ty, .. } =
            slots::field_slot(body, record, &present.field(body.ctx))?;
        let value = if perry_mir::admits_undefined(body.ctx, ty) {
            let object = body.mapped(record)?;
            let unpacked = slots::load_slot_value(body, object, offset, ty)?;
            let omitted = sentinel::is_sentinel(body, unpacked, ty, Absent::Omitted)?;
            body.num(NumOpcode::I32Eqz, vec![omitted])
        } else {
            body.i32_const(1)
        };
        body.define(op, value);
        return Ok(true);
    }
    if let Some(set) = Operation::get_op::<FieldSetOp>(op, body.ctx) {
        let record = op.deref(body.ctx).get_operand(0);
        let val_opd = op.deref(body.ctx).get_operand(1);
        let RecordField { offset, ty, .. } = slots::field_slot(body, record, &set.field(body.ctx))?;
        let object = body.mapped(record)?;
        let value = body.mapped(val_opd)?;
        if set.updates_order(body.ctx) {
            let (table, count) = json::json_field_table(body, record.get_type(body.ctx))?;
            let table = body.i32_const(table as i32);
            let count = body.i32_const(count as i32);
            let key = body.state.data.string(&set.field(body.ctx));
            let key = body.i32_const(key as i32);
            let present = if perry_mir::admits_undefined(body.ctx, ty) {
                let omitted = sentinel::is_sentinel(body, value, ty, Absent::Omitted)?;
                body.num(NumOpcode::I32Eqz, vec![omitted])
            } else {
                body.i32_const(1)
            };
            body.runtime_void(
                Runtime::StdJsonRecordField,
                vec![object, table, count, key, present],
            );
        }
        slots::store_slot_value(body, object, offset, ty, value)?;
        return Ok(true);
    }
    if Operation::get_op::<ArrayNewOp>(op, body.ctx).is_some() {
        let element = slots::element_type(body.ctx, op.deref(body.ctx).get_result(0))?;
        let count = op.deref(body.ctx).get_num_operands();
        let capacity = body.i32_const(count as i32);
        let array = memory::new_array(body, capacity, element)?;
        if count > 0 {
            let mut slots = Vec::with_capacity(count);
            for index in 0..count {
                let operand = op.deref(body.ctx).get_operand(index);
                slots.push(body.mapped(operand)?);
            }
            let data = body.load(MemKind::I32, array, layout::DATA);
            for (index, slot) in slots.into_iter().enumerate() {
                slots::store_slot_value(body, data, layout::SLOT * index as u32, element, slot)?;
            }
            let len = body.i32_const(count as i32);
            body.store(MemKind::I32, array, layout::LEN, len);
        }
        body.define(op, array);
        return Ok(true);
    }
    if Operation::get_op::<ArrayLenOp>(op, body.ctx).is_some() {
        let array = body.operand(op, 0)?;
        let len = body.load(MemKind::I32, array, layout::LEN);
        body.define(op, len);
        return Ok(true);
    }
    if Operation::is_op::<perry_mir::ArrayIsDenseOp>(op, body.ctx) {
        let operand = op.deref(body.ctx).get_operand(0);
        let dense = if body.state.program_facts.array_is_dense(body.ctx, operand) {
            body.i32_const(1)
        } else {
            let array = body.mapped(operand)?;
            let holes = body.load(MemKind::I32, array, layout::HOLES);
            body.num(NumOpcode::I32Eqz, vec![holes])
        };
        body.define(op, dense);
        return Ok(true);
    }
    if Operation::get_op::<ArrayTruncateOp>(op, body.ctx).is_some() {
        let [array, len] = exactly(body.operands(op)?)?;
        body.store(MemKind::I32, array, layout::LEN, len);
        return Ok(true);
    }
    if Operation::is_op::<perry_mir::CallableEnvironmentOp>(op, body.ctx) {
        let function = body.operand(op, 0)?;
        let environment = body.load(
            MemKind::I32,
            function,
            perry_abi::json::function::ENVIRONMENT as u32,
        );
        body.define(op, environment);
        return Ok(true);
    }
    if let Some(meta_op) = Operation::get_op::<perry_mir::InstallCallableMetaOp>(op, body.ctx) {
        let words: Vec<_> = {
            let meta = meta_op
                .get_attr_perry_callable_meta(body.ctx)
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
        let table = body.i32_const(table as i32);
        body.runtime_void(Runtime::StdJsonInstallFunctionMeta, vec![table]);
        return Ok(true);
    }
    if Operation::get_op::<ConcatSegmentsOp>(op, body.ctx).is_some() {
        let element = slots::element_type(body.ctx, op.deref(body.ctx).get_result(0))?;
        let sources = body.operand(op, 0)?;
        let references = body.i32_const(repr(body.ctx, element)?.elements() as i32);
        let value = body.runtime(Runtime::ArrayConcatSegments, vec![sources, references]);
        body.define(op, value);
        return Ok(true);
    }
    if Operation::get_op::<ArrayExtendOp>(op, body.ctx).is_some() {
        let element = slots::element_type(body.ctx, op.deref(body.ctx).get_operand(0))?;
        let [array, items] = exactly(body.operands(op)?)?;
        let references = body.i32_const(repr(body.ctx, element)?.elements() as i32);
        body.runtime_void(Runtime::ArrayExtend, vec![array, items, references]);
        return Ok(true);
    }
    if Operation::is_op::<ArrayHoleOp>(op, body.ctx) {
        let element = slots::element_type(body.ctx, op.deref(body.ctx).get_operand(0))?;
        let [array, mut index] = exactly(body.operands(op)?)?;
        if index.get_type(body.ctx).deref(body.ctx).is::<FP64Type>() {
            index = body.num(NumOpcode::I32TruncSatF64U, vec![index]);
        }
        let kind = body.i32_const(repr(body.ctx, element)?.elements() as i32);
        body.runtime_void(Runtime::ArrayHole, vec![array, index, kind]);
        return Ok(true);
    }
    if perry_mir::is_any::<(ArrayGetOp, ArrayPresentOp)>(body.ctx, op) {
        // Branch-free: read slot 0 when out of range (capacity is never 0), then select.
        let element = slots::element_type(body.ctx, op.deref(body.ctx).get_operand(0))?;
        let [array, index] = exactly(body.operands(op)?)?;
        let len = body.load(MemKind::I32, array, layout::LEN);
        let (i, ok, integral) = slots::element_index(body, index, len)?;
        let array_operand = op.deref(body.ctx).get_operand(0);
        let properties = body
            .state
            .program_facts
            .may_hold_properties(body.ctx, array_operand);
        let zero = body.i32_const(0);
        let slot = body.select(ok, i, zero);
        let ok = if !body
            .state
            .program_facts
            .array_is_dense(body.ctx, op.deref(body.ctx).get_operand(0))
        {
            let present = slots::array_slot_present(body, array, slot);
            body.num(NumOpcode::I32And, vec![ok, present])
        } else {
            ok
        };
        if Operation::is_op::<ArrayPresentOp>(op, body.ctx) {
            let present = if properties {
                let done = slots::enter_property(body, i, integral, ok);
                let key = number_key(body, op, index)?;
                let present = body.runtime(Runtime::StdArrayHasProperty, vec![array, key]);
                body.join_value(done, present)
            } else {
                ok
            };
            body.define(op, present);
            return Ok(true);
        }
        let address = slots::element_address(body, array, slot);
        let loaded = slots::load_slot_value(body, address, 0, element)?;
        let target = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        if optional_inner(body.ctx, element).is_some() {
            optional::check_optional_cast(body, loaded, element, target)?;
        }
        let undefined = sentinel::absent_value(body, target, Absent::Undefined)?;
        let mut value = body.select(ok, loaded, undefined);
        if properties {
            let done = slots::enter_property(body, i, integral, value);
            let key = number_key(body, op, index)?;
            let schema = json::layout_descriptor(body, target)?;
            let schema = body.i32_const(schema as i32);
            let bits = body.runtime(Runtime::StdArrayGetProperty, vec![array, key, schema]);
            let stored = body.repack_bits(bits, value.get_type(body.ctx));
            value = body.join_value(done, stored);
        }
        body.define(op, value);
        return Ok(true);
    }
    if Operation::get_op::<ArrayAtOp>(op, body.ctx).is_some() {
        let element = slots::element_type(body.ctx, op.deref(body.ctx).get_operand(0))?;
        let [array, index] = exactly(body.operands(op)?)?;
        let address = slots::element_address(body, array, index);
        let value = slots::load_slot_value(body, address, 0, element)?;
        body.define(op, value);
        return Ok(true);
    }
    if perry_mir::is_any::<(ArrayPushOp, ArrayStoreOp, ArraySetOp)>(body.ctx, op) {
        let array_operand = op.deref(body.ctx).get_operand(0);
        let element = slots::element_type(body.ctx, array_operand)?;
        let array = body.mapped(array_operand)?;
        let sparse = !body
            .state
            .program_facts
            .array_is_dense(body.ctx, array_operand);
        let append = Operation::is_op::<ArrayPushOp>(op, body.ctx);
        let stored = op.deref(body.ctx).get_operand(if append { 1 } else { 2 });
        let value = body.mapped(stored)?;
        if append {
            push(body, op, array, value, sparse)?;
        } else {
            let mut index = body.operand(op, 1)?;
            let mut done = None;
            if let Some(store) = Operation::get_op::<ArraySetOp>(op, body.ctx) {
                let len = body.load(MemKind::I32, array, layout::LEN);
                let (i, _, integral) = slots::element_index(body, index, len)?;
                match store.keys(body.ctx) {
                    ArrayKeys::Elements => {}
                    ArrayKeys::Indices => {
                        let missed = slots::misses_elements(body, i, integral);
                        exceptions::throw_if(body, missed, ErrorKind::RangeError);
                    }
                    ArrayKeys::Numbers => {
                        let missed = slots::misses_elements(body, i, integral);
                        let elements = body.enter_if(missed);
                        memory::collect_when_due(body, op);
                        let key = number_key(body, op, index)?;
                        let bits = json::json_bits(body, element, value);
                        let schema = json::layout_descriptor(body, element)?;
                        let schema = body.i32_const(schema as i32);
                        let property = vec![array, key, bits, schema];
                        body.runtime_void(Runtime::StdArraySetProperty, property);
                        let status = body.runtime(Runtime::Status, vec![]);
                        exceptions::throw_status_if(body, status, status);
                        let end = body.new_block(vec![]);
                        body.br(end, vec![]);
                        body.block = elements;
                        done = Some(end);
                    }
                }
                let outside = body.num(NumOpcode::I32GeU, vec![i, len]);
                let write = body.enter_if(outside);
                memory::collect_when_due(body, op);
                let kind = body.i32_const(repr(body.ctx, element)?.elements() as i32);
                body.runtime_void(Runtime::ArrayExtendIndex, vec![array, i, kind]);
                body.br(write, vec![]);
                body.block = write;
                index = i;
            }
            slots::store_element(body, array, index, element, value, sparse)?;
            if let Some(done) = done {
                body.br(done, vec![]);
                body.block = done;
            }
        }
        return Ok(true);
    }
    Ok(false)
}

fn number_key(body: &mut Body<'_, '_>, op: Ptr<Operation>, index: Value) -> Result<Value> {
    let source = op.deref(body.ctx).get_operand(1).get_type(body.ctx);
    numeric::numeric_cast(body, index, source, FP64Type::get(body.ctx).into())
}

/// Append `value` to `array`, growing it through the runtime when full.
fn push(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    array: Value,
    value: Value,
    sparse: bool,
) -> Result<()> {
    let element = slots::element_type(body.ctx, op.deref(body.ctx).get_operand(0))?;
    let len = body.load(MemKind::I32, array, layout::LEN);
    let cap = body.load(MemKind::I32, array, layout::CAP);
    let full = body.num(NumOpcode::I32Eq, vec![len, cap]);
    let write = body.enter_if(full);
    memory::collect_when_due(body, op);
    let elem_kind = repr(body.ctx, element)?.elements();
    if body.state.collectible {
        let references = body.i32_const(elem_kind as i32);
        body.runtime_void(Runtime::ArrayGrowCollectible, vec![array, references]);
    } else {
        body.runtime_void(Runtime::ArrayGrow, vec![array]);
    }
    body.br(write, vec![]);
    body.block = write;
    slots::store_element(body, array, len, element, value, sparse)?;
    let one = body.i32_const(1);
    let next = body.num(NumOpcode::I32Add, vec![len, one]);
    body.store(MemKind::I32, array, layout::LEN, next);
    Ok(())
}
