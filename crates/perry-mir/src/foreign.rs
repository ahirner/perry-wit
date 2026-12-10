//! Statically bound component imports and their canonical transfer lifetime.
use crate::operation_schema::op_schema;
use crate::signatures::{OutputContract, Signature};
use crate::types::{PromiseType, TransferType};
use pliron::{
    builtin::{attributes::StringAttr, op_interfaces::OneResultInterface},
    common_traits::Verify,
    context::{Context, Ptr},
    derive::pliron_attr,
    op::Op,
    operation::Operation,
    pass::{AnalysisManager, PassResult},
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
};

#[pliron_attr(name = "perry.foreign_phase", format, verifier = "succ")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    Call,
    Start,
    Finish,
}

/// WIT future operands carrying an already fulfilled payload directly.
#[pliron_attr(
    name = "perry.fulfilled_inputs",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FulfilledInputs(pub Vec<u32>);

op_schema! {
    pub ForeignOp(.._args) -> infallible;
    name = "perry.foreign";
    format = "attr($perry_foreign_phase, $Phase) ` ` attr($perry_foreign_binding, $StringAttr) ` (` operands(CharSpace(`,`)) `)` opt_attr($perry_fulfilled_inputs, $FulfilledInputs, label($fulfilled)) ` : ` types(CharSpace(`,`))";
    attributes = (perry_foreign_binding: StringAttr, perry_foreign_phase: Phase, perry_fulfilled_inputs: FulfilledInputs);
    constructors {
        pub new(phase: Phase, binding: &str, args: Vec<Value>, results: Vec<TypeHandle>)
            operands(args) => results(results);
    }
    attribute(phase: Phase, get_attr_perry_foreign_phase, set_attr_perry_foreign_phase) =
        phase => InvalidForeign;
    attribute(binding: String, get_attr_perry_foreign_binding, set_attr_perry_foreign_binding) =
        StringAttr::new(binding.to_owned()) => InvalidForeign;
    prepare(_this) { let phase = *phase; }
    result(ctx, phase: Phase): Phase = phase;
    error = InvalidForeign;
    check binding.as_str().contains('#') => InvalidForeign;
}

impl ForeignOp {
    pub fn carries_fulfilled(&self, ctx: &Context, index: usize) -> bool {
        self.get_attr_perry_fulfilled_inputs(ctx)
            .is_some_and(|inputs| inputs.0.contains(&(index as u32)))
    }
}

/// Source elaboration fits each import operand to its WIT input view. A top-level MIR
/// promise here therefore denotes a future handle, including on an async import's start.
pub(crate) fn specialize_future_inputs(
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<PassResult> {
    let mut calls = Vec::new();
    for function in crate::functions(root, ctx) {
        for (_, op) in crate::block_operations(ctx, &function) {
            if let Some(call) = Operation::get_op::<ForeignOp>(op, ctx)
                && op
                    .deref(ctx)
                    .operands()
                    .any(|value| value.get_type(ctx).deref(ctx).is::<PromiseType>())
            {
                calls.push((function, call));
            }
        }
    }
    let mut result = PassResult::default();
    if calls.is_empty() {
        return Ok(result);
    }
    let facts = analyses.get_analysis::<crate::ProgramFacts>(root, ctx)?;
    for (function, call) in calls {
        let op = call.get_operation();
        let mut inputs = Vec::new();
        let mut changed = false;
        let arity = op.deref(ctx).get_num_operands();
        for index in 0..arity {
            if call.carries_fulfilled(ctx, index) {
                inputs.push(index as u32);
                continue;
            }
            let promise = op.deref(ctx).get_operand(index);
            if !promise.get_type(ctx).deref(ctx).is::<PromiseType>()
                || !facts.is_fulfilled(&function, promise)
            {
                continue;
            }
            let producer = promise
                .defining_op()
                .filter(|&p| Operation::is_op::<crate::PromiseResolvedOp>(p, ctx));
            let payload = if let Some(producer) = producer {
                producer.deref(ctx).get_operand(0)
            } else {
                let read = crate::PromiseValueOp::new(ctx, promise).expect("promise operand");
                read.get_operation().insert_before(ctx, op);
                read.get_result(ctx)
            };
            Operation::replace_operand(op, ctx, index, payload);
            if let Some(producer) = producer
                && promise.num_uses(ctx) == 0
            {
                Operation::erase(producer, ctx);
            }
            changed = true;
            inputs.push(index as u32);
        }
        if changed {
            call.set_attr_perry_fulfilled_inputs(ctx, FulfilledInputs(inputs));
            result.ir_changed = pliron::irbuild::IRStatus::Changed;
        }
    }
    Ok(result)
}

#[derive(Debug, thiserror::Error)]
#[error("foreign call must have a binding and the signature required by its transfer phase")]
struct InvalidForeign;

impl OutputContract for Phase {
    fn accepts(self, ctx: &Context, op: &Operation) -> bool {
        match self {
            Phase::Call => op.get_num_results() <= 1,
            Phase::Start => {
                let transfer = TransferType::get(ctx).into();
                let promise: TypeHandle = PromiseType::get(ctx, transfer).into();
                promise.accepts(ctx, op)
            }
            Phase::Finish => {
                op.get_num_results() == 1
                    && (Signature {
                        inputs: [TypeHandle::from(TransferType::get(ctx))],
                        outputs: crate::signatures::result_types(ctx, op),
                    })
                    .accepts(ctx, op)
            }
        }
    }
}
