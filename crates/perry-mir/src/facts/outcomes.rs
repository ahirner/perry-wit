use super::*;
use crate::{ForeignOp, PromiseResolvedOp, PromiseValueOp, foreign::FulfilledInputs};
use pliron::{builtin::op_interfaces::OneResultInterface, irbuild::IRStatus, pass::PassResult};

/// Promise states possible now or after settlement. No bits means no producer reached the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Outcomes(u8);

impl Outcomes {
    pub(super) const PENDING: Self = Self(1);
    pub(super) const FULFILLED: Self = Self(2);
    pub(super) const REJECTED: Self = Self(4);
    pub(super) const ANY: Self = Self(7);

    pub(super) fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) fn may_reject(self) -> bool {
        self.0 & Self::REJECTED.0 != 0
    }

    pub(super) fn unknown(ctx: &Context, mut ty: TypeHandle) -> Self {
        while let Some(inner) = crate::optional::optional_value(ctx, ty) {
            ty = inner;
        }
        if ty.deref(ctx).is::<PromiseType>() {
            Self::ANY
        } else {
            Self::default()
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

enum Consumer {
    Await(AwaitOp),
    Import(ForeignOp, usize),
}

impl Consumer {
    fn operand(&self) -> (Ptr<Operation>, usize) {
        match self {
            Self::Await(wait) => (wait.get_operation(), 0),
            Self::Import(call, index) => (call.get_operation(), *index),
        }
    }

    fn project(self, ctx: &mut Context) -> Result<()> {
        let (op, index) = self.operand();
        let promise = op.deref(ctx).get_operand(index);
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
        match self {
            Self::Await(wait) => {
                crate::exceptions::clear_caught(ctx, op);
                wait.get_result(ctx).replace_all_uses_with(ctx, &payload);
                Operation::erase(op, ctx);
            }
            Self::Import(call, _) => {
                Operation::replace_operand(op, ctx, index, payload);
                let mut inputs = call
                    .get_attr_perry_fulfilled_inputs(ctx)
                    .map(|a| a.0.clone())
                    .unwrap_or_default();
                let index = index as u32;
                inputs.insert(inputs.partition_point(|&i| i < index), index);
                call.set_attr_perry_fulfilled_inputs(ctx, FulfilledInputs(inputs));
            }
        }
        if let Some(producer) = producer
            && promise.num_uses(ctx) == 0
        {
            Operation::erase(producer, ctx);
        }
        Ok(())
    }
}

/// Check the original SSA operands before replacing any await result used by another consumer.
pub(crate) fn project_fulfilled(
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<PassResult> {
    let mut uses = Vec::new();
    for function in crate::functions(root, ctx) {
        for (_, op) in crate::block_operations(ctx, &function) {
            if let Some(wait) = Operation::get_op::<AwaitOp>(op, ctx) {
                uses.push((function, Consumer::Await(wait)));
            } else if let Some(call) = Operation::get_op::<ForeignOp>(op, ctx) {
                // Source elaboration fits each import operand to its WIT input view.
                for (i, operand) in op.deref(ctx).operands().enumerate() {
                    if operand.get_type(ctx).deref(ctx).is::<PromiseType>()
                        && !call.carries_fulfilled(ctx, i)
                    {
                        uses.push((function, Consumer::Import(call, i)));
                    }
                }
            }
        }
    }
    let mut result = PassResult::default();
    if uses.is_empty() {
        return Ok(result);
    }
    let facts = analyses.get_analysis::<ProgramFacts>(root, ctx)?;
    uses.retain(|(f, consumer)| {
        let (op, index) = consumer.operand();
        facts.is_fulfilled(f, op.deref(ctx).get_operand(index))
    });
    for (_, consumer) in uses {
        consumer.project(ctx)?;
        result.ir_changed = IRStatus::Changed;
    }
    Ok(result)
}
