use crate::{
    IntrinsicOp, NumericCastOp, ProgramFacts, WordProof, block_operations, byte_lengths, functions,
    integer_domain, word::WordOperands,
};
use pliron::{
    builtin::types::FP64Type,
    context::{Context, Ptr},
    operation::Operation,
    r#type::Typed,
};

pliron::dict_key!(WORDS, "perry_word_operands");

/// Missing evidence always selects the complete JavaScript conversion.
pub fn word_proof(ctx: &Context, op: Ptr<Operation>, index: usize) -> WordProof {
    op.deref(ctx)
        .attributes
        .get::<WordOperands>(&WORDS)
        .map_or(WordProof::General, |pair| pair.at(index))
}

pub(crate) fn annotate(root: Ptr<Operation>, ctx: &Context, facts: &ProgramFacts) {
    for f in functions(root, ctx) {
        for (_, op) in block_operations(ctx, &f) {
            let target = if Operation::is_op::<NumericCastOp>(op, ctx) {
                let Some(target) = integer_domain(ctx, op.deref(ctx).get_result(0).get_type(ctx))
                else {
                    continue;
                };
                if target.bits() == 64 {
                    continue;
                }
                target
            } else if let Some(intr) = Operation::get_op::<IntrinsicOp>(op, ctx) {
                let Some((_, target)) = intr.intrinsic(ctx).word_operator() else {
                    continue;
                };
                target
            } else {
                continue;
            };
            let proven_index = Operation::get_op::<NumericCastOp>(op, ctx)
                .is_some_and(|cast| cast.get_attr_perry_proven_index(ctx).is_some());
            let bounds = |i| {
                let operation = op.deref(ctx);
                if i >= operation.get_num_operands() {
                    return None;
                }
                let value = operation.get_operand(i);
                if !value.get_type(ctx).deref(ctx).is::<FP64Type>() {
                    return None;
                }
                let interval = if proven_index {
                    Some(byte_lengths())
                } else {
                    facts.integral_interval(ctx, value)
                };
                interval.map(|r| (r.lower, r.upper))
            };
            let (left, right) = (bounds(0), bounds(1));
            op.deref_mut(ctx).attributes.set(
                WORDS.clone(),
                WordOperands::new(target.signed(), left, right),
            );
        }
    }
}
