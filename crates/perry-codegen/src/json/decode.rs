use crate::{function::FunctionLowering, runtime::Runtime};
use perry_abi::layout::{array, descriptor};
use perry_mir::{JsonCopyPlan, PlironResultExt};
use perry_wit_diagnostics::{Result, internal};
use pliron::{
    context::Context,
    operation::Operation,
    r#type::{TypeHandle, Typed},
};
use pliron_wasm::attrs::MemKind;

impl FunctionLowering<'_, '_> {
    pub(crate) fn json_decode(
        &mut self,
        ctx: &mut Context,
        op: pliron::context::Ptr<Operation>,
    ) -> Result<()> {
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let operand = op.deref(ctx).get_operand(0);
        let from = operand.get_type(ctx);
        let source = self.mapped(ctx, operand)?;
        let schema = self.layout_descriptor(ctx, ty)?;
        let schema = self.i32_const(ctx, schema as i32);
        let copy = Operation::is_op::<perry_mir::JsonCopyOp>(op, ctx);
        let (decoder, inputs, address, cursor) = if copy {
            let pair = (from, ty);
            let (plan, address) = JsonCopyPlan::with(ctx, pair, |ctx, layout| {
                let out = self.json_result(layout.graph_numbers);
                self.json_copy_plan(ctx, layout, pair, out)
                    .map(|p| (p, out))
            })
            .to_diag(ctx)?
            .ok_or_else(|| internal!("incompatible JSON copy types"))??;
            let plan = self.i32_const(ctx, plan as i32);
            let bits = self.json_bits(ctx, from, source);
            let position = self.i32_const(ctx, descriptor::COPY_ROOT);
            let inputs = [bits, plan, position];
            (Runtime::JsonDescriptorCopy, inputs, address, None)
        } else {
            let scalar = source;
            let text = from.deref(ctx).is::<perry_mir::StringType>();
            let cursor = text.then(|| self.runtime(ctx, Runtime::JsonCursorBegin, vec![scalar]));
            let bits = self.slot_bits(ctx, cursor.unwrap_or(scalar));
            let mode = self.i32_const(ctx, i32::from(text));
            let zero = self.i32_const(ctx, 0);
            let decoder = if text {
                Runtime::JsonDescriptorCursor
            } else {
                Runtime::JsonDescriptorGraph
            };
            let inputs = [bits, mode, zero];
            (decoder, inputs, self.json_result(false), cursor)
        };
        let out = self.i32_const(ctx, address as i32);
        let [bits, mode, position] = inputs;
        let failed = self.runtime(ctx, decoder, vec![schema, bits, mode, position, out]);
        let bits = self.load(ctx, MemKind::I64, out, 0);
        let status = if let Some(input) = cursor {
            self.runtime_void(ctx, Runtime::JsonCursorFinish, vec![input, failed]);
            self.runtime(ctx, Runtime::Status, vec![])
        } else {
            failed
        };
        self.throw_status_if(ctx, status, status);
        let value = self.repack_bits(ctx, bits, crate::repr::wasm_type(ctx, ty)?);
        self.define(ctx, op, value);
        Ok(())
    }

    pub(crate) fn json_unbox(
        &mut self,
        ctx: &mut Context,
        op: pliron::context::Ptr<Operation>,
    ) -> Result<()> {
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let source = self.operand(ctx, op, 0)?;
        let schema = self.layout_descriptor(ctx, ty)?;
        let schema = self.i32_const(ctx, schema as i32);
        let bits = self.runtime(ctx, Runtime::JsonUnbox, vec![source, schema]);
        let status = self.runtime(ctx, Runtime::Status, vec![]);
        self.throw_status_if(ctx, status, status);
        let value = self.repack_bits(ctx, bits, crate::repr::wasm_type(ctx, ty)?);
        self.define(ctx, op, value);
        Ok(())
    }

    fn json_result(&mut self, graph_numbers: bool) -> u32 {
        let data = &mut self.state.data;
        *self.state.json_results[usize::from(graph_numbers)].get_or_insert_with(|| {
            let mut bytes = vec![0; array::SLOT as usize];
            for message in descriptor::failure_messages(graph_numbers) {
                bytes.extend_from_slice(&data.string(message).to_le_bytes());
            }
            data.append(8, &bytes)
        })
    }

    fn json_copy_plan(
        &mut self,
        ctx: &Context,
        layout: &JsonCopyPlan,
        pair: (TypeHandle, TypeHandle),
        result: u32,
    ) -> Result<u32> {
        if let Some(&plan) = self.state.json_copy_plans.get(&pair) {
            return Ok(plan);
        }
        let slots = layout
            .slots(pair)
            .ok_or_else(|| internal!("missing JSON copy layout"))?;
        let mut words = vec![result, self.layout_descriptor(ctx, pair.0)?];
        for slot in slots {
            let Some(slot) = slot else {
                words.extend([0, 0]);
                continue;
            };
            let offset = if let Some((record, index)) = slot.field {
                let layout = self.state.record_layouts.get(ctx, record)?;
                let (_, field) = layout
                    .fields
                    .get_index(index)
                    .ok_or_else(|| internal!("missing JSON copy source field"))?;
                field.offset
            } else {
                0
            };
            let child = self.json_copy_plan(ctx, layout, slot.types, result)?;
            words.extend([child, offset]);
        }
        let plan = self.state.data.words(words);
        self.state.json_copy_plans.insert(pair, plan);
        Ok(plan)
    }
}
