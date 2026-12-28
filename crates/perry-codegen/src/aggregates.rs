//! Records, arrays and variants: allocation, field and element access.
use crate::records::RecordField;
use crate::{
    body::Body,
    repr::{optional_inner, repr},
    runtime::Runtime,
};
use perry_abi::layout::{array as layout, variant};
use perry_mir::{
    Absent, AllocOp, ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayLenOp, ArrayNewOp,
    ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp, ConcatSegmentsOp,
    ErrorKind, FieldGetOp, FieldPresentOp, FieldSetOp, RecordType, VariantNewOp, VariantPayloadOp,
    VariantTagOp,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    builtin::types::FP64Type,
    context::{Context, Ptr},
    operation::Operation,
    r#type::{Typed, TypedHandle},
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

pub(crate) fn array_concat(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    reuse: Option<perry_mir::ConcatReuseOp>,
) -> Result<()> {
    let element = crate::slots::element_type(ctx, op.deref(ctx).get_result(0))?;
    let operands = body.operands(ctx, op)?;
    let references = body
        .cursor
        .i32_const(ctx, repr(ctx, element)?.elements() as i32);
    let reuse = reuse.map_or_else(Vec::new, |concat| concat.candidates(ctx).0);
    let value = if operands.len() == 2 {
        let mask = reuse.iter().fold(0, |mask, index| mask | (1 << index));
        let reuse = body.cursor.i32_const(ctx, mask);
        body.runtime(
            ctx,
            Runtime::ArrayConcat,
            vec![operands[0], operands[1], references, reuse],
        )
    } else {
        // Collected sources are root slots, released after the call.
        let rooted = body.state.collectible;
        let sources = if rooted {
            crate::memory::publish_roots(body, ctx, &operands)?
        } else {
            let size = body.cursor.i32_const(ctx, (operands.len() * 4) as i32);
            let sources = crate::memory::alloc(body, ctx, size);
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
            crate::memory::reset_roots(body, ctx, sources);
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
        let value = crate::variants::variant_new(body, ctx, &variant.tag(ctx), payload)?;
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<VariantTagOp>(op, ctx).is_some() {
        let object = body.operand(ctx, op, 0)?;
        let value = body.cursor.load(ctx, MemKind::I32, object, variant::TAG);
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<VariantPayloadOp>(op, ctx).is_some() {
        let object = body.operand(ctx, op, 0)?;
        let ty = op.deref(ctx).get_operand(0).get_type(ctx);
        let result = op.deref(ctx).get_result(0).get_type(ctx);
        let value = crate::variants::variant_payload(body, ctx, ty, object, result)?;
        body.define(ctx, op, value);
        return Ok(true);
    }
    if let Some(allocation) = Operation::get_op::<AllocOp>(op, ctx) {
        let record_ty = op.deref(ctx).get_result(0).get_type(ctx);
        let record = TypedHandle::<RecordType>::from_handle(record_ty, ctx)
            .map_err(|_| Diagnostic::internal("expected a record"))?;
        let layout = body.state.record_layouts.get(ctx, record)?;
        let object = crate::memory::allocate_record(body, ctx, op, layout)?;
        let order = {
            let order = allocation.get_attr_perry_field_order(ctx);
            crate::slots::record_order(
                body.state,
                layout.fields.len(),
                order.as_ref().map(|order| order.0.as_slice()),
            )
        };
        crate::slots::record_header(body, ctx, object, order);
        for field in layout.fields.values() {
            let operand = op.deref(ctx).get_operand(field.index as usize);
            let value = body.mapped_value(ctx, operand)?;
            crate::slots::store_slot_value(
                &mut body.cursor,
                ctx,
                object,
                field.offset,
                field.ty,
                value,
            )?;
        }
        body.define(ctx, op, object);
        return Ok(true);
    }
    if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) {
        let record = op.deref(ctx).get_operand(0);
        let RecordField { offset, ty, .. } =
            crate::slots::field_slot(body.state, ctx, record, &get.field(ctx))?;
        let object = body.mapped(ctx, record)?;
        let value = crate::slots::load_slot_value(&mut body.cursor, ctx, object, offset, ty)?;
        let value = crate::optional::read_slot(&mut body.cursor, ctx, ty, value)?;
        body.define_value(ctx, op, value);
        return Ok(true);
    }
    if let Some(present) = Operation::get_op::<FieldPresentOp>(op, ctx) {
        let record = op.deref(ctx).get_operand(0);
        let RecordField { offset, ty, .. } =
            crate::slots::field_slot(body.state, ctx, record, &present.field(ctx))?;
        let value = if perry_mir::admits_undefined(ctx, ty) {
            let object = body.mapped(ctx, record)?;
            let unpacked =
                crate::slots::load_slot_value(&mut body.cursor, ctx, object, offset, ty)?;
            let omitted =
                crate::sentinel::is_sentinel(&mut body.cursor, ctx, unpacked, ty, Absent::Omitted)?;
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
        let RecordField { offset, ty, .. } =
            crate::slots::field_slot(body.state, ctx, record, &set.field(ctx))?;
        let object = body.mapped(ctx, record)?;
        let value = body.mapped_value(ctx, val_opd)?;
        if set.updates_order(ctx) {
            let (table, count) =
                crate::json::json_field_table(body.state, ctx, record.get_type(ctx))?;
            let table = body.cursor.i32_const(ctx, table as i32);
            let count = body.cursor.i32_const(ctx, count as i32);
            let key = body.state.data.string(&set.field(ctx));
            let key = body.cursor.i32_const(ctx, key as i32);
            let present = if perry_mir::admits_undefined(ctx, ty) {
                let omitted = crate::sentinel::is_sentinel(
                    &mut body.cursor,
                    ctx,
                    value,
                    ty,
                    Absent::Omitted,
                )?;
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
        crate::slots::store_slot_value(&mut body.cursor, ctx, object, offset, ty, value)?;
        return Ok(true);
    }
    if Operation::get_op::<ArrayNewOp>(op, ctx).is_some() {
        let element = crate::slots::element_type(ctx, op.deref(ctx).get_result(0))?;
        let count = op.deref(ctx).get_num_operands();
        let capacity = body.cursor.i32_const(ctx, count as i32);
        let array = crate::memory::new_array(body, ctx, capacity, element)?;
        if count > 0 {
            let mut slots = Vec::with_capacity(count);
            for index in 0..count {
                let operand = op.deref(ctx).get_operand(index);
                slots.push(body.mapped_value(ctx, operand)?);
            }
            let data = body.cursor.load(ctx, MemKind::I32, array, layout::DATA);
            let stride = repr(ctx, element)?.elements().stride();
            for (index, slot) in slots.into_iter().enumerate() {
                crate::slots::store_slot_value(
                    &mut body.cursor,
                    ctx,
                    data,
                    stride * index as u32,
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
        let array = body.operands(ctx, op)?[0];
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
        let operands = body.operands(ctx, op)?;
        body.cursor
            .store(ctx, MemKind::I32, operands[0], layout::LEN, operands[1]);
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
        body.runtime_void(ctx, Runtime::JsonInstallFunctionMeta, vec![table]);
        return Ok(true);
    }
    if Operation::get_op::<ConcatSegmentsOp>(op, ctx).is_some() {
        let element = crate::slots::element_type(ctx, op.deref(ctx).get_result(0))?;
        let sources = body.operand(ctx, op, 0)?;
        let references = body
            .cursor
            .i32_const(ctx, repr(ctx, element)?.elements() as i32);
        let value = body.runtime(ctx, Runtime::ArrayConcatSegments, vec![sources, references]);
        body.define(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<ArrayExtendOp>(op, ctx).is_some() {
        let element = crate::slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let operands = body.operands(ctx, op)?;
        let references = body
            .cursor
            .i32_const(ctx, repr(ctx, element)?.elements() as i32);
        body.runtime_void(
            ctx,
            Runtime::ArrayExtend,
            vec![operands[0], operands[1], references],
        );
        return Ok(true);
    }
    if Operation::is_op::<ArrayHoleOp>(op, ctx) {
        let element = crate::slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let operands = body.operands(ctx, op)?;
        let index = if operands[1].get_type(ctx).deref(ctx).is::<FP64Type>() {
            body.cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![operands[1]])
        } else {
            operands[1]
        };
        let kind = body
            .cursor
            .i32_const(ctx, repr(ctx, element)?.elements() as i32);
        body.runtime_void(ctx, Runtime::ArrayHole, vec![operands[0], index, kind]);
        return Ok(true);
    }
    if perry_mir::is_any::<(ArrayGetOp, ArrayPresentOp)>(ctx, op) {
        // Branch-free: read slot 0 when out of range (capacity is never 0), then select.
        let element = crate::slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let operands = body.operands(ctx, op)?;
        let (array, index) = (operands[0], operands[1]);
        let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
        let (i, ok, _) = crate::slots::element_index(&mut body.cursor, ctx, index, len)?;
        let zero = body.cursor.i32_const(ctx, 0);
        let slot = body.cursor.select(ctx, ok, i, zero);
        let ok = if !body
            .state
            .program_facts
            .array_is_dense(ctx, op.deref(ctx).get_operand(0))
        {
            let present = crate::slots::array_slot_present(body, ctx, array, slot);
            body.cursor.num(ctx, NumOpcode::I32And, vec![ok, present])
        } else {
            ok
        };
        if Operation::is_op::<ArrayPresentOp>(op, ctx) {
            body.define(ctx, op, ok);
            return Ok(true);
        }
        let address = crate::slots::element_address(&mut body.cursor, ctx, array, slot, element)?;
        let loaded = crate::slots::load_slot_value(&mut body.cursor, ctx, address, 0, element)?;
        let target = op.deref(ctx).get_result(0).get_type(ctx);
        if optional_inner(ctx, element).is_some() {
            crate::optional::check_optional_cast(body, ctx, loaded, element, target)?;
        }
        let undefined =
            crate::sentinel::absent_value(&mut body.cursor, ctx, target, Absent::Undefined)?;
        let value = crate::slots::select_carriers(&mut body.cursor, ctx, ok, loaded, undefined)?;
        body.define_value(ctx, op, value);
        return Ok(true);
    }
    if Operation::get_op::<ArrayAtOp>(op, ctx).is_some() {
        let element = crate::slots::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let operands = body.operands(ctx, op)?;
        let address = crate::slots::element_address(
            &mut body.cursor,
            ctx,
            operands[0],
            operands[1],
            element,
        )?;
        let value = crate::slots::load_slot_value(&mut body.cursor, ctx, address, 0, element)?;
        body.define_value(ctx, op, value);
        return Ok(true);
    }
    if perry_mir::is_any::<(ArrayPushOp, ArrayStoreOp, ArraySetOp)>(ctx, op) {
        let array_operand = op.deref(ctx).get_operand(0);
        let element = crate::slots::element_type(ctx, array_operand)?;
        let array = body.mapped(ctx, array_operand)?;
        let sparse = !body.state.program_facts.array_is_dense(ctx, array_operand);
        let push = Operation::is_op::<ArrayPushOp>(op, ctx);
        let stored = op.deref(ctx).get_operand(if push { 1 } else { 2 });
        let value = body.mapped_value(ctx, stored)?;
        if push {
            crate::slots::push_element(body, ctx, array, value, element, sparse)?;
        } else {
            let mut index = body.operand(ctx, op, 1)?;
            if Operation::is_op::<ArraySetOp>(op, ctx) {
                let len = body.cursor.load(ctx, MemKind::I32, array, layout::LEN);
                let (i, _, integral) =
                    crate::slots::element_index(&mut body.cursor, ctx, index, len)?;
                let max = body.cursor.i32_const(ctx, -1);
                let mut valid = body.cursor.num(ctx, NumOpcode::I32Ne, vec![i, max]);
                if let Some(integral) = integral {
                    valid = body
                        .cursor
                        .num(ctx, NumOpcode::I32And, vec![valid, integral]);
                }
                let invalid = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![valid]);
                crate::exceptions::throw_if(body, ctx, invalid, ErrorKind::RangeError);
                let outside = body.cursor.num(ctx, NumOpcode::I32GeU, vec![i, len]);
                let write = body.cursor.enter_if(ctx, outside);
                let kind = body
                    .cursor
                    .i32_const(ctx, repr(ctx, element)?.elements() as i32);
                body.runtime_void(ctx, Runtime::ArrayExtendIndex, vec![array, i, kind]);
                body.cursor.br(ctx, write, vec![]);
                body.cursor.block = write;
                index = i;
            }
            crate::slots::store_element(body, ctx, array, index, element, value, sparse)?;
        }
        return Ok(true);
    }
    Ok(false)
}
