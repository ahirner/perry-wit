//! Verified optimization scheduling over Perry MIR.
use pliron::{
    context::{Context, Ptr},
    irbuild::{IRStatus, match_rewrite::PassWrapper},
    operation::{Operation, verify_operation},
    opts::{
        canonicalize::CanonicalizeRewrite, constants::sccp::SCCPPass, dce::DCEPass,
        mem2reg::Mem2RegPass, simplify_cfg::SimplifyCFGPass,
    },
    pass::{AnalysisManager, PMConfig, Pass, PassResult, Passes},
    result::Result,
};

pliron::dict_key!(STATISTICS, "perry_optimization_statistics");

/// Compilation measurements attached to `root` by the optimizer.
pub fn optimization_statistics(
    root: Ptr<Operation>,
    ctx: &Context,
) -> crate::attrs::OptimizationStatistics {
    root.deref(ctx)
        .attributes
        .get::<crate::attrs::OptimizationStatistics>(&STATISTICS)
        .copied()
        .unwrap_or_default()
}

/// Well-founded lexicographical ranking tuple proving termination of the `cleanup` fixed-point loop.
/// Calls come first: inlining a leaf removes its call and adds none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct IrPotential {
    calls: usize,
    allocs: usize,
    locals: usize,
    blocks: usize,
    cond_brs: usize,
    block_args: usize,
    optional_block_args: usize,
    non_const_ops: usize,
    cast_depth: usize,
    total_ops: usize,
    operands: usize,
}

fn cast_depth(ctx: &Context, mut value: pliron::value::Value) -> usize {
    let mut depth = 0;
    while let Some(def) = value
        .defining_op()
        .filter(|&op| Operation::get_op::<crate::scalar::NumericCastOp>(op, ctx).is_some())
    {
        depth += 1;
        value = def.deref(ctx).get_operand(0);
    }
    depth
}

impl IrPotential {
    fn measure(root: Ptr<Operation>, ctx: &Context) -> Self {
        use pliron::{
            builtin::{op_interfaces::OneRegionInterface, ops::ConstantOp},
            linked_list::ContainsLinkedList,
            op::Op,
            r#type::Typed,
        };
        if !cfg!(any(test, debug_assertions)) {
            return Self::default();
        }
        let mut p = Self::default();
        for f in crate::aggregates::functions(root, ctx) {
            for b in f.get_region(ctx).deref(ctx).iter(ctx) {
                p.blocks += 1;
                p.block_args += b.deref(ctx).arguments().count();
                p.optional_block_args += b
                    .deref(ctx)
                    .arguments()
                    .filter(|arg| crate::optional_value(ctx, arg.get_type(ctx)).is_some())
                    .count();
            }
            for (_, op) in crate::block_operations(ctx, &f) {
                p.calls += usize::from(Operation::get_op::<crate::CallOp>(op, ctx).is_some());
                p.total_ops += 1;
                p.operands += op.deref(ctx).get_num_operands();
                p.cast_depth += op
                    .deref(ctx)
                    .operands()
                    .map(|v| cast_depth(ctx, v))
                    .sum::<usize>();
                match Operation::get_opid(op, ctx) {
                    id if id == crate::heap::AllocOp::get_opid_static() => p.allocs += 1,
                    id if id == crate::locals::LocalOp::get_opid_static() => p.locals += 1,
                    id if id == crate::control::CondBrOp::get_opid_static() => p.cond_brs += 1,
                    id if id == ConstantOp::get_opid_static() => {}
                    _ => p.non_const_ops += 1,
                }
            }
        }
        p
    }
}

/// Run `passes` until a round leaves the IR unchanged and return the number of rounds executed.
/// Test and debug builds assert that every changing round strictly lowers the [IrPotential].
pub(crate) fn run_to_fixpoint(
    passes: &mut Passes,
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<u64> {
    let mut rounds = 0;
    let mut before = IrPotential::measure(root, ctx);
    loop {
        rounds += 1;
        let changed = passes.run(root, ctx, analyses)?.ir_changed;
        if cfg!(any(test, debug_assertions)) {
            let after = IrPotential::measure(root, ctx);
            assert!(
                match changed {
                    IRStatus::Changed => after < before,
                    IRStatus::Unchanged => after == before,
                },
                "non-monotonic cleanup round {rounds}: {before:?} -> {after:?}"
            );
            before = after;
        }
        if changed == IRStatus::Unchanged {
            return Ok(rounds);
        }
    }
}

/// Promote locals and simplify to a fixed point before ownership and lifetime lowering.
pub fn canonicalize(root: Ptr<Operation>, ctx: &mut Context) -> Result<AnalysisManager> {
    verify_operation(root, ctx)?;
    let mut analyses = AnalysisManager::default();
    analyses.set_config(PMConfig {
        verify_after_all: cfg!(debug_assertions),
        ..PMConfig::default()
    });
    let mut preparation = Passes::default();
    preparation.add_pass(Mem2RegPass);
    preparation.add_pass(FnPass(
        "prove-initialized",
        crate::globals::prove_initialized,
    ));
    preparation.add_pass(FnPass("prove-receivers", crate::receivers::prove_receivers));
    preparation.add_pass(FnPass(
        "specialize-numeric-domains",
        crate::facts::specialize,
    ));
    preparation.add_pass(FnPass("inline-leaves", inline_leaves));
    preparation.add_pass(FnPass("promote-arguments", |root, ctx, analyses| {
        let effects = analyses.get_analysis::<crate::facts::ProgramFacts>(root, ctx)?;
        let mut result = PassResult::default();
        result.ir_changed = crate::aggregates::promote_arguments(root, ctx, &effects)?;
        result.set_preserved::<crate::facts::ProgramFacts>();
        Ok(result)
    }));
    preparation.run(root, ctx, &mut analyses)?;

    let mut cleanup = Passes::default();
    // The outer loop owns the fixed point. Run one worklist per round.
    cleanup.add_pass(PassWrapper::new("canonicalize", CanonicalizeRewrite));
    cleanup.add_pass(SCCPPass);
    cleanup.add_pass(FnPass("simplify-block-arguments", |root, ctx, _| {
        let mut result = PassResult::default();
        result.ir_changed = crate::fold::simplify_block_arguments(root, ctx);
        Ok(result)
    }));
    cleanup.add_pass(PassWrapper::new(
        "decompose-records",
        crate::aggregates::DecomposeRecords,
    ));
    cleanup.add_pass(Mem2RegPass);
    cleanup.add_pass(DCEPass);
    cleanup.add_pass(PassWrapper::new(
        "fold-counted-loops",
        crate::counted_loops::Fold,
    ));
    cleanup.add_pass(SimplifyCFGPass);
    // Folding removes the calls and throws of branches a specialized argument rules out, and
    // shrinks inlined copies, which leaves more functions to inline.
    cleanup.add_pass(FnPass("inline-folded-leaves", inline_leaves));
    let mut rounds = run_to_fixpoint(&mut cleanup, root, ctx, &mut analyses)?;

    let mut bounds = Passes::default();
    bounds.add_pass(FnPass("project-fulfilled", crate::facts::project_fulfilled));
    bounds.add_pass(FnPass(
        "normalize-json-copy",
        crate::json_copy::normalize_json_copy,
    ));
    bounds.add_pass(FnPass("reuse-unwraps", crate::unwraps::reuse_unwraps));
    bounds.add_pass(FnPass("prove-bounds", |root, ctx, analyses| {
        use pliron::graph::dominance::DomInfo;
        let mut result = PassResult::default();
        result.set_preserved::<DomInfo>();
        loop {
            let bounds = {
                let (facts, mut dom) = crate::facts::guards::analyses(root, ctx, analyses)?;
                crate::ranges::prove_bounds(root, ctx, &facts, &mut dom)?
            };
            let (changed, retry) = bounds.apply(ctx)?;
            result.ir_changed |= changed;
            if !retry {
                break;
            }
            analyses.retain_preserved(&result);
        }
        Ok(result)
    }));
    bounds.run(root, ctx, &mut analyses)?;
    rounds += run_to_fixpoint(&mut cleanup, root, ctx, &mut analyses)?;

    let mut ownership = Passes::default();
    ownership.add_pass(FnPass("fuse-array-concats", |root, ctx, _| {
        let mut result = PassResult::default();
        result.ir_changed = crate::append::fuse_arrays(root, ctx).into();
        Ok(result)
    }));
    ownership.add_pass(FnPass("owned-append", crate::append::reuse));
    ownership.add_pass(PassWrapper::new(
        "scalar-characters",
        crate::characters::ScalarizeCharacters::default(),
    ));
    ownership.add_pass(DCEPass);
    ownership.add_pass(PassWrapper::new(
        "expand-append",
        crate::fast_paths::ExpandAppends::default(),
    ));
    ownership.add_pass(FnPass("split-functions", crate::outline::split_functions));
    ownership.add_pass(FnPass("assign-lifetimes", |root, ctx, analyses| {
        let effects = analyses.get_analysis::<crate::facts::ProgramFacts>(root, ctx)?;
        let mut result = PassResult::default();
        result.ir_changed = crate::lifetimes::assign(root, ctx, &effects);
        result.set_preserved::<crate::facts::ProgramFacts>();
        result.set_preserved::<crate::liveness::LiveValues>();
        result.set_preserved::<pliron::graph::dominance::DomInfo>();
        Ok(result)
    }));
    ownership.run(root, ctx, &mut analyses)?;
    let mut measured = optimization_statistics(root, ctx);
    measured.cleanup_rounds = rounds;
    root.deref_mut(ctx)
        .attributes
        .set(STATISTICS.clone(), measured);
    verify_operation(root, ctx)?;
    crate::facts::verify_lossless_operations(root, ctx)?;
    Ok(analyses)
}

fn inline_leaves(
    root: Ptr<Operation>,
    ctx: &mut Context,
    _: &mut AnalysisManager,
) -> Result<PassResult> {
    let mut result = PassResult::default();
    result.ir_changed = crate::aggregates::inline_leaves(root, ctx);
    Ok(result)
}

/// Adapt Perry-specific transformations to the shared verifier and analysis invalidation.
pub(crate) struct FnPass(
    pub(crate) &'static str,
    pub(crate) fn(Ptr<Operation>, &mut Context, &mut AnalysisManager) -> Result<PassResult>,
);

impl Pass for FnPass {
    fn name(&self) -> &str {
        self.0
    }

    fn run(
        &mut self,
        root: Ptr<Operation>,
        ctx: &mut Context,
        analyses: &mut AnalysisManager,
    ) -> Result<PassResult> {
        (self.1)(root, ctx, analyses)
    }
}
