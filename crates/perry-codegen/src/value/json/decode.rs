use crate::{
    emit::{Body, runtime::Runtime},
    value::{exceptions, json},
};
use perry_abi::layout::{array, descriptor};
use perry_mir::{JsonCopyPlan, PlironResultExt};
use perry_wit_diagnostics::{Result, internal};
use pliron::{
    context::Context,
    operation::Operation,
    r#type::{TypeHandle, Typed},
};
use pliron_wasm::attrs::MemKind;

pub(crate) fn json_decode(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: pliron::context::Ptr<Operation>,
) -> Result<()> {
    let ty = op.deref(ctx).get_result(0).get_type(ctx);
    let operand = op.deref(ctx).get_operand(0);
    let from = operand.get_type(ctx);
    let source = body.mapped(ctx, operand)?;
    let declared = Operation::get_op::<perry_mir::JsonDecodeOp>(op, ctx)
        .map_or(ty, |decode| decode.schema(ctx));
    let storage = (declared != ty).then_some(ty);
    let schema = json::descriptor_for(
        body,
        ctx,
        declared,
        storage.map_or(json::Storage::Native, json::Storage::Into),
    )?;
    let schema = body.cursor.i32_const(ctx, schema as i32);
    let copy = Operation::is_op::<perry_mir::JsonCopyOp>(op, ctx);
    let (decoder, inputs, address, cursor) = if copy {
        let pair = (from, ty);
        let (plan, address) = JsonCopyPlan::with(ctx, pair, |ctx, layout| {
            let out = json_result(body, Some(layout));
            json_copy_plan(body, ctx, layout, pair, out).map(|p| (p, out))
        })
        .to_diag(ctx)?
        .ok_or_else(|| internal!("incompatible JSON copy types"))??;
        let plan = body.cursor.i32_const(ctx, plan as i32);
        let bits = json::json_bits(body, ctx, from, source);
        let position = body.cursor.i32_const(ctx, descriptor::COPY_ROOT);
        let inputs = [bits, plan, position];
        (Runtime::JsonDescriptorCopy, inputs, address, None)
    } else {
        let scalar = source;
        let text = from.deref(ctx).is::<perry_mir::StringType>();
        let cursor = text.then(|| body.runtime(ctx, Runtime::JsonCursorBegin, vec![scalar]));
        let bits = body.cursor.slot_bits(ctx, cursor.unwrap_or(scalar));
        let mode = body.cursor.i32_const(ctx, i32::from(text));
        let zero = body.cursor.i32_const(ctx, 0);
        let decoder = match (text, storage.is_some()) {
            (true, false) => Runtime::JsonDescriptorDecodeCursor,
            (false, false) => Runtime::JsonDescriptorDecodeGraph,
            (true, true) => Runtime::JsonDescriptorProjectCursor,
            (false, true) => Runtime::JsonDescriptorProjectGraph,
        };
        let inputs = [bits, mode, zero];
        (decoder, inputs, json_result(body, None), cursor)
    };
    let out = body.cursor.i32_const(ctx, address as i32);
    let [bits, mode, position] = inputs;
    let failed = body.runtime(ctx, decoder, vec![schema, bits, mode, position, out]);
    let bits = body.cursor.load(ctx, MemKind::I64, out, 0);
    let status = if let Some(input) = cursor {
        body.runtime_void(ctx, Runtime::JsonCursorFinish, vec![input, failed]);
        body.runtime(ctx, Runtime::Status, vec![])
    } else {
        failed
    };
    exceptions::throw_status_if(body, ctx, status, status);
    let value = body
        .cursor
        .repack_bits(ctx, bits, crate::repr::wasm_type(ctx, ty)?);
    body.define(ctx, op, value);
    Ok(())
}

pub(crate) fn json_unbox(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: pliron::context::Ptr<Operation>,
) -> Result<()> {
    let ty = op.deref(ctx).get_result(0).get_type(ctx);
    let source = body.operand(ctx, op, 0)?;
    let schema = json::layout_descriptor(body, ctx, ty)?;
    let schema = body.cursor.i32_const(ctx, schema as i32);
    let bits = body.runtime(ctx, Runtime::StdJsonUnbox, vec![source, schema]);
    let status = body.runtime(ctx, Runtime::Status, vec![]);
    exceptions::throw_status_if(body, ctx, status, status);
    let value = body
        .cursor
        .repack_bits(ctx, bits, crate::repr::wasm_type(ctx, ty)?);
    body.define(ctx, op, value);
    Ok(())
}

fn json_result(body: &mut Body<'_, '_>, copy: Option<&JsonCopyPlan>) -> u32 {
    let graph_numbers = copy.is_some_and(|layout| layout.graph_numbers);
    let data = &mut body.state.data;
    *body.state.json_results[usize::from(graph_numbers)].get_or_insert_with(|| {
        let mut bytes = vec![0; array::SLOT as usize];
        for message in descriptor::failure_messages(graph_numbers) {
            bytes.extend_from_slice(&data.string(message).to_le_bytes());
        }
        data.append(8, &bytes)
    })
}

fn json_copy_plan(
    body: &mut Body<'_, '_>,
    ctx: &Context,
    layout: &JsonCopyPlan,
    pair: (TypeHandle, TypeHandle),
    result: u32,
) -> Result<u32> {
    if let Some(&plan) = body.state.json_copy_plans.get(&pair) {
        return Ok(plan);
    }
    let slots = layout
        .slots(pair)
        .ok_or_else(|| internal!("missing JSON copy layout"))?;
    let mut words = vec![result, json::layout_descriptor(body, ctx, pair.0)?];
    for slot in slots {
        let Some(slot) = slot else {
            words.extend([0, 0]);
            continue;
        };
        let offset = if let perry_mir::CopySlot::Field(field) = slot {
            let (record, index) = field.source;
            let layout = body.state.record_layouts.get(ctx, record)?;
            let (_, field) = layout
                .fields
                .get_index(index)
                .ok_or_else(|| internal!("missing JSON copy source field"))?;
            field.offset
        } else {
            0
        };
        let child = json_copy_plan(body, ctx, layout, slot.types(), result)?;
        words.extend([child, offset]);
    }
    let plan = body.state.data.words(words);
    body.state.json_copy_plans.insert(pair, plan);
    Ok(plan)
}
