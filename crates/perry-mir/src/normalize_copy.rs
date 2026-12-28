use crate::{absence, parse_stringify::ParseStringifySite};
use pliron::builtin::ops::FuncOp;
use pliron::context::{Context, Ptr};
use pliron::irbuild::{
    inserter::{Inserter, OpInsertionPoint},
    listener::DummyListener,
    rewriter::{IRRewriter, Rewriter},
};
use pliron::op::Op;
use pliron::operation::Operation;
use pliron::pass::AnalysisManager;
use pliron::result::Result;
use pliron::r#type::Typed;
/// MIR pass that recognizes `JSON.parse<T>(JSON.stringify(value))` and rewrites
/// provably compatible schemas into a schema-driven deep-copy and normalization helper.
pub(crate) fn normalize_json_copy(
    root: Ptr<Operation>,
    ctx: &mut crate::edits::Edits,
    analyses: &mut AnalysisManager,
) -> Result<()> {
    let mut rewrites = Vec::new();
    let mut missed = 0;

    for func in crate::functions(root, ctx) {
        let sites: Vec<_> = crate::block_operations(ctx, &func)
            .filter_map(|(_, op)| ParseStringifySite::at(ctx, op))
            .collect();
        for site in sites {
            let facts = &analyses
                .get_analysis::<crate::Inference<false>>(root, ctx)?
                .facts;
            if can_rewrite_parse_stringify(ctx, facts, func, &site)? {
                rewrites.push((func, site));
            } else {
                missed += 1;
            }
        }
    }

    if !rewrites.is_empty() || missed > 0 {
        let mut stats = crate::optimization_statistics(root, ctx);
        stats.parse_stringify_rewrites += rewrites.len() as u64;
        stats.parse_stringify_missed += missed;
        root.deref_mut(ctx)
            .attributes
            .set(crate::attrs::STATISTICS.clone(), stats);
    }
    for (function, site) in rewrites {
        rewrite_site(ctx.edit(function), &site);
    }
    Ok(())
}

fn can_rewrite_parse_stringify(
    ctx: &mut crate::edits::Edits,
    facts: &crate::ProgramFacts,
    func: FuncOp,
    site: &ParseStringifySite,
) -> Result<bool> {
    if site
        .producers()
        .any(|op| op.deref(ctx).get_result(0).uses(ctx).len() != 1)
    {
        return Ok(false);
    }

    let source = site.source(ctx);
    let pair = (source.get_type(ctx), site.target_ty);
    Ok(ctx
        .copy_plan(pair, |ctx, plan| {
            (site.intermediate_parse_op.is_none()
                || !plan.needs_validation
                || absence(ctx, pair.0).is_none() && facts.exact_integer(ctx, source))
                && !facts.may_prevent_json_copy_between(ctx, &func, site, plan.has_records)
        })?
        .unwrap_or(false))
}

fn rewrite_site(ctx: &mut Context, site: &ParseStringifySite) {
    let mut rewriter = IRRewriter::<DummyListener>::default();
    rewriter.set_insertion_point(OpInsertionPoint::BeforeOperation(site.consumer_op));
    let call = crate::JsonCopyOp::new(ctx, site.source(ctx), site.target_ty);
    rewriter.insert_operation(ctx, call.get_operation());
    // Keep any CaughtOp immediately following `site.consumer_op` intact so it now
    // checks whether normalization raised an exception inside a try block.
    rewriter.replace_operation(ctx, site.consumer_op, call.get_operation());
    for op in site.producers() {
        crate::exceptions::clear_caught(ctx, op);
        rewriter.erase_operation(ctx, op);
    }
}
