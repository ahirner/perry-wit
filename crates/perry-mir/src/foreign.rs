//! Statically bound component imports and their canonical transfer lifetime.
use crate::operation_schema::op_schema;
use crate::signatures::{OutputContract, Signature};
use crate::types::{PromiseType, TransferType};
use pliron::{
    builtin::attributes::StringAttr, common_traits::Verify, context::Context, derive::pliron_attr,
    op::Op, operation::Operation, result::Result, r#type::TypeHandle, value::Value,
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

    pub fn bind_fulfilled_inputs(&self, ctx: &mut Context, is_future: impl Fn(usize) -> bool) {
        let op = self.get_operation();
        let mut inputs = Vec::new();
        let count = op.deref(ctx).get_num_operands();
        for index in 0..count {
            if !is_future(index) {
                continue;
            }
            let value = op.deref(ctx).get_operand(index);
            let Some(producer) = value
                .defining_op()
                .filter(|op| Operation::is_op::<crate::PromiseResolvedOp>(*op, ctx))
            else {
                continue;
            };
            let payload = producer.deref(ctx).get_operand(0);
            Operation::replace_operand(op, ctx, index, payload);
            if value.num_uses(ctx) == 0 {
                Operation::erase(producer, ctx);
            }
            inputs.push(index as u32);
        }
        if !inputs.is_empty() {
            self.set_attr_perry_fulfilled_inputs(ctx, FulfilledInputs(inputs));
        }
    }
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
