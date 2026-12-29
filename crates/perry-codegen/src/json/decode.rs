use crate::image::ModuleState;
use crate::{body::Body, runtime::Runtime};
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
    let source = body.mapped_value(ctx, operand)?;
    let schema = crate::json::layout_descriptor(body.state, ctx, ty)?;
    let schema = body.cursor.i32_const(ctx, schema as i32);
    let (out, status) = if Operation::is_op::<perry_mir::WitResultOp>(op, ctx) {
        let address = json_result(body.state, false);
        let out = body.cursor.i32_const(ctx, address as i32);
        body.runtime_void(ctx, Runtime::WitResult, vec![schema, source.scalar()?, out]);
        let status = body.runtime(ctx, Runtime::Status, vec![]);
        (out, status)
    } else {
        let copy = Operation::is_op::<perry_mir::JsonCopyOp>(op, ctx);
        let (decoder, inputs, address, cursor) = if copy {
            let pair = (from, ty);
            let (plan, address) = JsonCopyPlan::with(ctx, pair, |ctx, layout| {
                let out = json_result(body.state, layout.graph_numbers);
                json_copy_plan(body.state, ctx, layout, pair, out).map(|p| (p, out))
            })
            .to_diag(ctx)?
            .ok_or_else(|| internal!("incompatible JSON copy types"))??;
            let plan = body.cursor.i32_const(ctx, plan as i32);
            let (bits, tag) = crate::json::json_carrier_bits(&mut body.cursor, ctx, from, source);
            let position = body.cursor.i32_const(ctx, descriptor::COPY_ROOT);
            let inputs = [bits, plan, tag, position];
            (Runtime::JsonDescriptorCopy, inputs, address, None)
        } else {
            let scalar = source.scalar()?;
            let text = from.deref(ctx).is::<perry_mir::StringType>();
            let cursor = text.then(|| body.runtime(ctx, Runtime::JsonCursorBegin, vec![scalar]));
            let bits = body.cursor.slot_bits(ctx, cursor.unwrap_or(scalar));
            let mode = body.cursor.i32_const(ctx, i32::from(text));
            let zero = body.cursor.i32_const(ctx, 0);
            let decoder = if text {
                Runtime::JsonDescriptorCursor
            } else {
                Runtime::JsonDescriptorGraph
            };
            let inputs = [bits, mode, zero, zero];
            (decoder, inputs, json_result(body.state, false), cursor)
        };
        let out = body.cursor.i32_const(ctx, address as i32);
        let [bits, mode, tag, position] = inputs;
        let failed = body.runtime(ctx, decoder, vec![schema, bits, mode, tag, position, out]);
        let status = if let Some(input) = cursor {
            body.runtime_void(ctx, Runtime::JsonCursorFinish, vec![input, failed]);
            body.runtime(ctx, Runtime::Status, vec![])
        } else {
            failed
        };
        (out, status)
    };
    crate::exceptions::throw_status_if(body, ctx, status, status);
    let bits = body
        .cursor
        .load(ctx, MemKind::I64, out, descriptor::VALUE_BITS);
    let tag = body
        .cursor
        .load(ctx, MemKind::I32, out, descriptor::VALUE_TAG);
    if crate::values::is_numeric_type(ctx, ty) {
        body.define_value(
            ctx,
            op,
            crate::repr::Carriers::Numeric { tag, payload: bits },
        );
    } else {
        let value = body
            .cursor
            .repack_bits(ctx, bits, crate::repr::wasm_type(ctx, ty)?);
        body.define(ctx, op, value);
    }
    Ok(())
}

fn json_result(state: &mut ModuleState<'_>, graph_numbers: bool) -> u32 {
    let data = &mut state.data;
    *state.json_results[usize::from(graph_numbers)].get_or_insert_with(|| {
        let mut bytes = vec![0; array::NUMERIC_SLOT as usize];
        for message in descriptor::failure_messages(graph_numbers) {
            bytes.extend_from_slice(&data.string(message).to_le_bytes());
        }
        data.append(8, &bytes)
    })
}

fn json_copy_plan(
    state: &mut ModuleState<'_>,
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
    let mut words = vec![result, super::layout_descriptor(state, ctx, pair.0)?];
    for slot in slots {
        let Some(slot) = slot else {
            words.extend([0, 0]);
            continue;
        };
        let offset = if let Some((record, index)) = slot.field {
            let layout = state.record_layouts.get(ctx, record)?;
            let (_, field) = layout
                .fields
                .get_index(index)
                .ok_or_else(|| internal!("missing JSON copy source field"))?;
            field.offset
        } else {
            0
        };
        let child = json_copy_plan(state, ctx, layout, slot.types, result)?;
        words.extend([child, offset]);
    }
    let plan = state.data.words(words);
    state.json_copy_plans.insert(pair, plan);
    Ok(plan)
}
