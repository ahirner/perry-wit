//! Prove receiver presence and regex layout requirements on the completed control-flow graph.
use crate::{aggregates::functions, facts::guards::GuardedFacts, optional::UnwrapOp};
use perry_wit_diagnostics::{Diagnostic, codes};
use pliron::{
    builtin::{attributes::UnitAttr, op_interfaces::OneOpdInterface, ops::FuncOp},
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    irbuild::IRStatus,
    op::Op,
    operation::Operation,
    pass::{AnalysisManager, PassResult},
    result::Result,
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

fn regex_violation(
    ctx: &Context,
    facts: &crate::ProgramFacts,
    call: &crate::IntrinsicOp,
) -> Option<&'static str> {
    use crate::{Intrinsic::*, facts::RegexOrigin};
    let operand =
        |index| facts.regex_origin(ctx, call.get_operation().deref(ctx).get_operand(index));
    match call.intrinsic(ctx) {
        RegexSplitStrings if !matches!(operand(1), RegexOrigin::Pattern(shape) if shape.split() == RegexSplitStrings) => {
            Some("string-only regex split requires a pattern without capture groups")
        }
        RegexIndex | RegexInput | RegexGroups if operand(0) != RegexOrigin::MatchArray => {
            Some("regex result metadata requires an exec result or a non-global match result")
        }
        _ => None,
    }
}

pub(crate) fn prove_receivers(
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<PassResult> {
    let (facts, mut dominance) = crate::facts::guards::analyses(root, ctx, analyses)?;
    let mut proven = Vec::new();
    for function in functions(root, ctx) {
        let mut guards = None;
        for (block, op) in crate::block_operations(ctx, &function) {
            if let Some(call) = Operation::get_op::<crate::IntrinsicOp>(op, ctx)
                && let Some(message) = regex_violation(ctx, &facts, &call)
            {
                let span =
                    crate::source_span(ctx, &call).or_else(|| crate::source_span(ctx, &function));
                let error = Diagnostic::unsupported(message).with_optional_span(span);
                return pliron::input_err_noloc!(crate::attach_caller_notes(ctx, &function, error));
            }
            let Some(unwrap) = Operation::get_op::<UnwrapOp>(op, ctx) else {
                continue;
            };
            let guards = guards.get_or_insert_with(|| GuardedFacts::new(ctx, &facts, &function));
            let presence = guards.presence_at(&mut dominance, block, unwrap.get_operand(ctx));
            if !presence.admits(crate::Absence::Both) {
                proven.push(unwrap);
            } else if unwrap.get_attr_perry_require_non_null(ctx).is_some()
                && presence.admits(crate::Absence::Null)
            {
                return pliron::input_err_noloc!(violation(ctx, &function, &unwrap));
            }
        }
    }
    let mut result = PassResult::default();
    result.set_preserved::<DomInfo>();
    if proven.is_empty() {
        result.set_preserved::<crate::ProgramFacts>();
    } else {
        for unwrap in proven {
            crate::exceptions::clear_caught(ctx, unwrap.get_operation());
            unwrap.set_attr_perry_proven_present(ctx, UnitAttr::new());
        }
        result.ir_changed = IRStatus::Changed;
    }
    Ok(result)
}
