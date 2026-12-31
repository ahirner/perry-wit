//! Prove receiver presence and regex layout requirements on the completed control-flow graph.
use super::guards::GuardedFacts;
use crate::{functions, optional::UnwrapOp};
use perry_wit_diagnostics::{Diagnostic, codes};
use pliron::{
    builtin::{attributes::UnitAttr, op_interfaces::OneOpdInterface, ops::FuncOp},
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    op::Op,
    operation::Operation,
    result::Result,
    utils::table::IMap,
};

fn violation(ctx: &Context, function: &FuncOp, unwrap: &UnwrapOp) -> Diagnostic {
    let span = crate::source_span(ctx, unwrap).or_else(|| crate::source_span(ctx, function));
    let diagnostic = Diagnostic::new(
        codes::POSSIBLY_NULL_RECEIVER,
        "property access receiver is possibly null",
    )
    .with_optional_span(span)
    .with_help("Check the receiver before accessing its properties, or use optional chaining.");
    crate::attach_caller_notes(ctx, function, diagnostic)
}

pub(crate) type Receivers = IMap<FuncOp, Vec<UnwrapOp>>;

pub(crate) fn prove_receivers(
    root: Ptr<Operation>,
    ctx: &Context,
    facts: &crate::ProgramFacts,
) -> Result<Receivers> {
    let mut dominance = DomInfo::default();
    let mut proven = Receivers::default();
    for function in functions(root, ctx) {
        let mut guards = None;
        for (block, op) in crate::block_operations(ctx, &function) {
            if let Some(call) = Operation::get_op::<crate::IntrinsicOp>(op, ctx)
                && call.intrinsic(ctx) == crate::Intrinsic::RegexSplitStrings
                && !matches!(
                    facts
                        .regex_shape(ctx, op.deref(ctx).get_operand(1))
                        .captures,
                    Some((0, _))
                )
            {
                let span =
                    crate::source_span(ctx, &call).or_else(|| crate::source_span(ctx, &function));
                let error = Diagnostic::unsupported(
                    "string-only regex split requires a pattern without capture groups",
                )
                .with_optional_span(span);
                return pliron::input_err_noloc!(crate::attach_caller_notes(ctx, &function, error));
            }
            let Some(unwrap) = Operation::get_op::<UnwrapOp>(op, ctx) else {
                continue;
            };
            let guards = guards.get_or_insert_with(|| GuardedFacts::new(ctx, facts, &function));
            let presence = guards.presence_at(&mut dominance, block, unwrap.get_operand(ctx));
            if !presence.admits(crate::Absence::Both) {
                proven.entry(function).or_default().push(unwrap);
            } else if unwrap.get_attr_perry_require_non_null(ctx).is_some()
                && presence.admits(crate::Absence::Null)
            {
                return pliron::input_err_noloc!(violation(ctx, &function, &unwrap));
            }
        }
    }
    Ok(proven)
}

pub(crate) fn apply(ctx: &mut Context, unwrap: UnwrapOp) {
    crate::exceptions::clear_caught(ctx, unwrap.get_operation());
    unwrap.set_attr_perry_proven_present(ctx, UnitAttr::new());
}
