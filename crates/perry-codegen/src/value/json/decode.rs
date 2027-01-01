use crate::{
    emit::{Body, image::ModuleState, runtime::Runtime},
    value::{exceptions, json},
};
use perry_abi::layout::{array, descriptor};
use perry_mir::{JsonCopyPlan, JsonSchema, PlironResultExt};
use perry_wit_diagnostics::{Result, internal};
use pliron::{
    context::Context,
    operation::Operation,
    r#type::{TypeHandle, Typed},
};
use pliron_wasm::attrs::MemKind;

pub(crate) fn json_decode(
    body: &mut Body<'_, '_>,
    op: pliron::context::Ptr<Operation>,
) -> Result<()> {
    let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
    let operand = op.deref(body.ctx).get_operand(0);
    let from = operand.get_type(body.ctx);
    let source = body.mapped(operand)?;
    let declared = Operation::get_op::<perry_mir::JsonDecodeOp>(op, body.ctx)
        .map_or(ty, |decode| decode.schema(body.ctx));
    let storage = (declared != ty).then_some(ty);
    let schema = json::descriptor_for(
        body.state,
        body.ctx,
        declared,
        storage.map_or(json::Storage::Native, json::Storage::Into),
    )?;
    let schema = body.i32_const(schema as i32);
    let copy = Operation::is_op::<perry_mir::JsonCopyOp>(op, body.ctx);
    let (decoder, inputs, address, cursor) = if copy {
        let pair = (from, ty);
        let (plan, address) = JsonCopyPlan::with(body.ctx, pair, |ctx, layout| {
            let out = json_result(body.state, Some(layout));
            json_copy_plan(body.state, ctx, layout, pair, out).map(|p| (p, out))
        })
        .to_diag(body.ctx)?
        .ok_or_else(|| internal!("incompatible JSON copy types"))??;
        let plan = body.i32_const(plan as i32);
        let bits = json::json_bits(body, from, source);
        let position = body.i32_const(descriptor::COPY_ROOT);
        let inputs = [bits, plan, position];
        (Runtime::JsonDescriptorCopy, inputs, address, None)
    } else {
        let text = from.deref(body.ctx).is::<perry_mir::StringType>();
        let cursor = text && JsonSchema::supports_cursor(body.ctx, declared);
        let wide = !cursor && JsonSchema::has_wide_integers(body.ctx, declared);
        let input = if cursor {
            body.runtime(Runtime::JsonCursorBegin, vec![source])
        } else if text {
            let parser = if wide {
                Runtime::JsonParseIntegers
            } else {
                Runtime::JsonParseString
            };
            let graph = body.runtime(parser, vec![source]);
            exceptions::check_status(body);
            graph
        } else {
            source
        };
        let bits = body.slot_bits(input);
        let zero = body.i32_const(0);
        let decoder = match (cursor, storage.is_some()) {
            (true, false) => Runtime::JsonDescriptorDecodeCursor,
            (false, false) => Runtime::JsonDescriptorDecodeGraph,
            (true, true) => Runtime::JsonDescriptorProjectCursor,
            (false, true) if wide => Runtime::JsonDescriptorProjectIntegers,
            (false, true) => Runtime::JsonDescriptorProjectGraph,
        };
        let inputs = [bits, zero, zero];
        (
            decoder,
            inputs,
            json_result(body.state, None),
            cursor.then_some(input),
        )
    };
    let out = body.i32_const(address as i32);
    let [bits, mode, position] = inputs;
    let failed = body.runtime(decoder, vec![schema, bits, mode, position, out]);
    let bits = body.load(MemKind::I64, out, 0);
    if let Some(input) = cursor {
        body.runtime_void(Runtime::JsonCursorFinish, vec![input, failed]);
        exceptions::check_status(body);
    } else {
        exceptions::throw_status(body, failed);
    }
    let value = body.repack_bits(bits, crate::repr::wasm_type(body.ctx, ty)?);
    body.define(op, value);
    Ok(())
}

pub(crate) fn json_unbox(
    body: &mut Body<'_, '_>,
    op: pliron::context::Ptr<Operation>,
) -> Result<()> {
    let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
    let source = body.operand(op, 0)?;
    let schema = json::layout_descriptor(body, ty)?;
    let schema = body.i32_const(schema as i32);
    let bits = body.runtime(Runtime::StdJsonUnbox, vec![source, schema]);
    exceptions::check_status(body);
    let value = body.repack_bits(bits, crate::repr::wasm_type(body.ctx, ty)?);
    body.define(op, value);
    Ok(())
}

fn json_result(state: &mut ModuleState, copy: Option<&JsonCopyPlan>) -> u32 {
    let graph_numbers = copy.is_some_and(|layout| layout.graph_numbers);
    let data = &mut state.data;
    *state.json_results[usize::from(graph_numbers)].get_or_insert_with(|| {
        let mut bytes = vec![0; array::SLOT as usize];
        for message in descriptor::failure_messages(graph_numbers) {
            bytes.extend_from_slice(&data.string(message).to_le_bytes());
        }
        data.append(8, &bytes)
    })
}

fn json_copy_plan(
    state: &mut ModuleState,
    ctx: &Context,
    layout: &JsonCopyPlan,
    pair: (TypeHandle, TypeHandle),
    result: u32,
) -> Result<u32> {
    if let Some(&plan) = state.json_copy_plans.get(&pair) {
        return Ok(plan);
    }
    let slots = layout
        .slots(pair)
        .ok_or_else(|| internal!("missing JSON copy layout"))?;
    let mut words = vec![
        result,
        json::descriptor_for(state, ctx, pair.0, json::Storage::Native)?,
    ];
    for slot in slots {
        let Some(slot) = slot else {
            words.extend([0, 0]);
            continue;
        };
        let offset = if let perry_mir::CopySlot::Field(field) = slot {
            let (record, index) = field.source;
            let layout = state.record_layouts.get(ctx, record)?;
            let (_, field) = layout
                .fields
                .get_index(index)
                .ok_or_else(|| internal!("missing JSON copy source field"))?;
            field.offset
        } else {
            0
        };
        let child = json_copy_plan(state, ctx, layout, slot.types(), result)?;
        words.extend([child, offset]);
    }
    let plan = state.data.words(words);
    state.json_copy_plans.insert(pair, plan);
    Ok(plan)
}
