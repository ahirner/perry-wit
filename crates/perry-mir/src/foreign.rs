//! Statically bound component imports and their canonical transfer lifetime.
use crate::operation_schema::op_schema;
use crate::signatures::{OutputContract, Signature};
use crate::types::{PromiseType, TransferType};
use pliron::{
    builtin::attributes::StringAttr,
    common_traits::Verify,
    context::Context,
    derive::pliron_attr,
    op::Op,
    operation::Operation,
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

#[pliron_attr(name = "perry.resource_action", format, verifier = "succ")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ResourceAction {
    New(u32),
    Representation(u32),
    Retain(u32),
    Lookup(u32),
    Release(u32),
    Drop,
}

op_schema! {
    pub ResourceOp(_value) -> infallible;
    name = "perry.resource";
    format = "attr($perry_resource_action, $ResourceAction) ` ` $0 ` : ` types(CharSpace(`,`))";
    constructors {
        pub new(action: ResourceAction, _value: Value, result: Option<TypeHandle>)
            => results(result.into_iter().collect());
    }
    attribute(action: ResourceAction, perry_resource_action: ResourceAction, get_attr_perry_resource_action, set_attr_perry_resource_action) = action;
    prepare(_this) { let action = *action; }
    result(ctx, action: ResourceAction): ResourceAction = action;
}

impl OutputContract for ResourceAction {
    fn accepts(self, ctx: &Context, op: &Operation) -> bool {
        let handle = |key| TypeHandle::from(crate::ResourceType::get(ctx, key));
        let number = crate::signatures::Ty::Number.canonical(ctx);
        let input = op.get_operand(0).get_type(ctx);
        let class = |ty: TypeHandle| {
            ty.deref(ctx).is::<crate::RecordType>() || ty.deref(ctx).is::<crate::JsonType>()
        };
        let returns_class = || op.get_num_results() == 1 && class(op.get_result(0).get_type(ctx));
        match self {
            Self::New(key) => input == number && handle(key).accepts(ctx, op),
            Self::Representation(key) => input == handle(key) && number.accepts(ctx, op),
            Self::Retain(key) => class(input) && handle(key).accepts(ctx, op),
            Self::Lookup(key) => input == handle(key) && returns_class(),
            Self::Release(_) => input == number && returns_class(),
            Self::Drop => input.deref(ctx).is::<crate::ResourceType>() && op.get_num_results() == 0,
        }
    }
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
    attributes = (perry_fulfilled_inputs: FulfilledInputs);
    constructors {
        pub new(phase: Phase, binding: &str, args: Vec<Value>, results: Vec<TypeHandle>)
            operands(args) => results(results);
    }
    attribute(phase: Phase, perry_foreign_phase: Phase, get_attr_perry_foreign_phase, set_attr_perry_foreign_phase) = phase;
    attribute(binding: String, perry_foreign_binding: StringAttr, get_attr_perry_foreign_binding, set_attr_perry_foreign_binding) = StringAttr::new(binding.to_owned());
    prepare(_this) { let phase = *phase; }
    result(ctx, phase: Phase): Phase = phase;
    check binding.as_str().contains('#') => "needs a binding";
}

impl ForeignOp {
    pub fn carries_fulfilled(&self, ctx: &Context, index: usize) -> bool {
        self.get_attr_perry_fulfilled_inputs(ctx)
            .is_some_and(|inputs| inputs.0.contains(&(index as u32)))
    }
}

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
