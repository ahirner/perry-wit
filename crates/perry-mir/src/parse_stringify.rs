//! Candidate producer chains for JSON normalization.
use crate::{
    intrinsics::{Intrinsic, JsonStringifyOp, intrinsic_of},
    optional::UnwrapOp,
};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};

pub(crate) struct ParseStringifySite {
    pub(crate) stringify_op: Ptr<Operation>,
    pub(crate) unwrap_op: Option<Ptr<Operation>>,
    pub(crate) consumer_op: Ptr<Operation>,
    pub(crate) intermediate_parse_op: Option<Ptr<Operation>>,
    pub(crate) target_ty: TypeHandle,
}

impl ParseStringifySite {
    pub(crate) fn source(&self, ctx: &Context) -> Value {
        self.stringify_op.deref(ctx).get_operand(0)
    }

    pub(crate) fn producers(&self) -> impl Iterator<Item = Ptr<Operation>> {
        self.intermediate_parse_op
            .into_iter()
            .chain(self.unwrap_op)
            .chain([self.stringify_op])
    }

    pub(crate) fn at(ctx: &Context, op: Ptr<Operation>) -> Option<Self> {
        if !is_unary(ctx, op)
            || Operation::get_op::<crate::JsonDecodeOp>(op, ctx).is_some_and(|decode| {
                decode.schema(ctx) != op.deref(ctx).get_result(0).get_type(ctx)
            })
        {
            return None;
        }
        let arg = op.deref(ctx).get_operand(0);
        let (intermediate_parse_op, text) = if is_value_decoder(ctx, op) {
            let parse_op = arg.defining_op()?;
            let parses = intrinsic_of(ctx, parse_op) == Some(Intrinsic::JsonParse);
            (parses && parse_op.deref(ctx).get_num_operands() == 1)
                .then(|| (Some(parse_op), parse_op.deref(ctx).get_operand(0)))?
        } else if Operation::is_op::<crate::JsonDecodeOp>(op, ctx)
            || intrinsic_of(ctx, op) == Some(Intrinsic::JsonParse)
            // A parse a value decoder consumes is matched from that decoder instead.
            && !op.deref(ctx).get_result(0).uses(ctx).iter().any(|use_site| {
                let user = use_site.user_op();
                is_unary(ctx, user) && is_value_decoder(ctx, user)
            })
        {
            (None, arg)
        } else {
            return None;
        };
        let def_op = text.defining_op()?;
        let (stringify_op, unwrap_op) = if Operation::is_op::<UnwrapOp>(def_op, ctx)
            && def_op.deref(ctx).get_num_operands() == 1
        {
            (
                def_op.deref(ctx).get_operand(0).defining_op()?,
                Some(def_op),
            )
        } else {
            (def_op, None)
        };
        if !Operation::is_op::<JsonStringifyOp>(stringify_op, ctx) || !is_unary(ctx, stringify_op) {
            return None;
        }
        Some(Self {
            stringify_op,
            unwrap_op,
            consumer_op: op,
            intermediate_parse_op,
            target_ty: op.deref(ctx).get_result(0).get_type(ctx),
        })
    }
}

fn is_unary(ctx: &Context, op: Ptr<Operation>) -> bool {
    let operation = op.deref(ctx);
    operation.get_num_operands() == 1 && operation.get_num_results() == 1
}

/// Whether the consumer decodes a JSON graph instead of parsing text directly.
fn is_value_decoder(ctx: &Context, op: Ptr<Operation>) -> bool {
    if Operation::is_op::<crate::JsonDecodeOp>(op, ctx) {
        let input = op.deref(ctx).get_operand(0).get_type(ctx);
        return !input.deref(ctx).is::<crate::StringType>();
    }
    matches!(
        intrinsic_of(ctx, op),
        Some(Intrinsic::JsonToNumber | Intrinsic::JsonNumberCall)
    )
}
