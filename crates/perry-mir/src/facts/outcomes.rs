use super::*;
use crate::{ForeignOp, PromiseResolvedOp, PromiseValueOp, foreign::FulfilledInputs};
use pliron::builtin::op_interfaces::OneResultInterface;

impl Outcomes {
    pub(super) fn unknown(ctx: &Context, mut ty: TypeHandle) -> Self {
        loop {
            let view = ty.deref(ctx);
            if view.is::<PromiseType>() {
                return Self::ANY;
            }
            let Some(optional) = view.downcast_ref::<crate::types::OptionalType>() else {
                return Self::default();
            };
            ty = optional.value();
        }
    }
}

impl State {
    pub(super) fn outcome(&self, value: Value) -> Outcomes {
        self.value(value).outcome
    }
}

impl ProgramFacts {
    /// Every producer delivers an already-fulfilled promise to this value.
    pub(crate) fn is_fulfilled(&self, function: &FuncOp, promise: Value) -> bool {
        let facts = self.states[self.generic[&function.get_operation()]].value(promise);
        facts.outcome == Outcomes::FULFILLED && facts.presence == Presence::PRESENT
    }

    pub fn may_reject(&self, function: &FuncOp, promise: Value) -> bool {
        let state = &self.states[self.generic[&function.get_operation()]];
        state.outcome(promise).may_reject()
    }
}

/// A WIT future can take an already fulfilled payload directly. JavaScript
/// await retains its suspension even when the outcome is known.
pub(crate) fn project_fulfilled(
    root: Ptr<Operation>,
    ctx: &mut crate::edits::Edits,
    analyses: &mut AnalysisManager,
) -> Result<()> {
    let mut uses = Vec::new();
    for function in crate::functions(root, ctx) {
        for (_, op) in crate::block_operations(ctx, &function) {
            if let Some(call) = Operation::get_op::<ForeignOp>(op, ctx) {
                // Source elaboration fits each import operand to its WIT input view.
                for (i, operand) in op.deref(ctx).operands().enumerate() {
                    if operand.get_type(ctx).deref(ctx).is::<PromiseType>()
                        && !call.carries_fulfilled(ctx, i)
                    {
                        uses.push((function, call, i));
                    }
                }
            }
        }
    }
    if uses.is_empty() {
        return Ok(());
    }
    let facts = &analyses
        .get_analysis::<crate::Inference<false>>(root, ctx)?
        .facts;
    for (function, call, index) in uses {
        let op = call.get_operation();
        let promise = op.deref(ctx).get_operand(index);
        if !facts.is_fulfilled(&function, promise) {
            continue;
        }
        let ctx = ctx.edit(function);
        let producer = promise
            .defining_op()
            .filter(|&p| Operation::is_op::<PromiseResolvedOp>(p, ctx));
        let payload = if let Some(producer) = producer {
            producer.deref(ctx).get_operand(0)
        } else {
            let read = PromiseValueOp::new(ctx, promise)?;
            read.get_operation().insert_before(ctx, op);
            read.get_result(ctx)
        };
        Operation::replace_operand(op, ctx, index, payload);
        let mut inputs = call
            .get_attr_perry_fulfilled_inputs(ctx)
            .map(|a| a.0.clone())
            .unwrap_or_default();
        let index = index as u32;
        inputs.insert(inputs.partition_point(|&i| i < index), index);
        call.set_attr_perry_fulfilled_inputs(ctx, FulfilledInputs(inputs));
        if let Some(producer) = producer
            && promise.num_uses(ctx) == 0
        {
            Operation::erase(producer, ctx);
        }
    }
    Ok(())
}
