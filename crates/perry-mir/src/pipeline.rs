//! Function-local cleanup and module-wide analysis over Perry MIR.
use pliron::{
    builtin::ops::FuncOp,
    context::{Context, Ptr},
    irbuild::{IRStatus, match_rewrite::PassWrapper},
    op::Op,
    operation::{Operation, verify_operation},
    opts::{
        canonicalize::CanonicalizeRewrite, constants::sccp::SCCPPass, dce::DCEPass,
        mem2reg::Mem2RegPass, simplify_cfg::SimplifyCFGPass,
    },
    pass::{AnalysisManager, PMConfig, Pass, PassManager, PassResult, Passes},
    result::Result,
};

#[derive(Default)]
pub(crate) struct Pending {
    pub(crate) local: pliron::utils::table::ISet<FuncOp>,
    summaries: pliron::utils::table::HMap<FuncOp, crate::aggregates::InlineBody>,
}

impl Pending {
    #[cfg(test)]
    pub(crate) fn all(root: Ptr<Operation>, ctx: &Context) -> Self {
        Self {
            local: crate::functions(root, ctx).into_iter().collect(),
            ..Self::default()
        }
    }

    fn changed(&mut self, f: FuncOp) {
        self.summaries.remove(&f);
        self.local.insert(f);
    }
}

pub(crate) struct Edits<'a> {
    ctx: &'a mut Context,
    pending: &'a mut Pending,
    pub(crate) result: PassResult,
}

impl<'a> Edits<'a> {
    pub(crate) fn new(ctx: &'a mut Context, pending: &'a mut Pending) -> Self {
        Self {
            ctx,
            pending,
            result: PassResult::default(),
        }
    }

    pub(crate) fn copy_plan<R>(
        &mut self,
        pair: crate::json_copy::TypePair,
        read: impl FnOnce(&Context, &crate::JsonCopyPlan) -> R,
    ) -> Result<Option<R>> {
        crate::JsonCopyPlan::with(self.ctx, pair, read)
    }

    pub(crate) fn summary(&mut self, f: FuncOp) -> &crate::aggregates::InlineBody {
        self.pending
            .summaries
            .entry(f)
            .or_insert_with(|| crate::aggregates::InlineBody::new(self.ctx, f))
    }

    pub(crate) fn erase(&mut self, function: FuncOp) {
        self.pending.summaries.remove(&function);
        self.pending.local.swap_remove(&function);
        self.result.ir_changed = IRStatus::Changed;
        Operation::erase(function.get_operation(), self.ctx);
    }

    pub(crate) fn edit(&mut self, function: FuncOp) -> &mut Context {
        self.pending.changed(function);
        self.result.ir_changed = IRStatus::Changed;
        self.ctx
    }
}

impl std::ops::Deref for Edits<'_> {
    type Target = Context;
    fn deref(&self) -> &Context {
        self.ctx
    }
}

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
    pending: &mut Pending,
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<u64> {
    let mut rounds = 0;
    let mut before = IrPotential::measure(root, ctx);
    loop {
        rounds += 1;
        let mut changed = IRStatus::Unchanged;
        for f in std::mem::take(&mut pending.local) {
            if passes.run(f.get_operation(), ctx, analyses)?.ir_changed == IRStatus::Changed {
                pending.changed(f);
                changed = IRStatus::Changed;
            }
        }
        changed |= apply(&mut inline(&mut *pending), root, ctx, analyses)?;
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

fn prove_bounds(
    root: Ptr<Operation>,
    ctx: &mut Edits,
    analyses: &mut AnalysisManager,
) -> Result<()> {
    ctx.result
        .set_preserved::<pliron::graph::dominance::DomInfo>();
    loop {
        analyses.compute_analysis::<crate::ProgramFacts>(root, ctx)?;
        analyses.compute_analysis::<pliron::graph::dominance::DomInfo>(root, ctx)?;
        let bounds = {
            let Some(facts) = analyses.try_get_analysis::<crate::ProgramFacts>(root) else {
                return pliron::input_err_noloc!(perry_wit_diagnostics::Diagnostic::internal(
                    "missing program facts"
                ));
            };
            let Some(mut dom) =
                analyses.try_get_analysis_mut::<pliron::graph::dominance::DomInfo>(root)
            else {
                return pliron::input_err_noloc!(perry_wit_diagnostics::Diagnostic::internal(
                    "missing dominance info"
                ));
            };
            crate::ranges::prove_bounds(root, ctx, &facts, &mut dom)?
        };
        if !bounds.apply(ctx)? {
            return Ok(());
        }
        analyses.retain_preserved(&ctx.result);
    }
}

/// Promote locals and simplify to a fixed point before ownership and lifetime lowering.
pub fn canonicalize(root: Ptr<Operation>, ctx: &mut Context) -> Result<AnalysisManager> {
    if cfg!(any(test, debug_assertions)) {
        verify_operation(root, ctx)?;
    }
    let mut analyses = AnalysisManager::default();
    analyses.set_config(PMConfig {
        verify_after_all: cfg!(debug_assertions),
        ..PMConfig::default()
    });
    let mut preparation = Passes::default();
    preparation.add_pass(Mem2RegPass);
    preparation.add_pass(pass("prove-initialized", crate::globals::prove_initialized));
    preparation.run(root, ctx, &mut analyses)?;

    // Keep inline summaries warm across preparation and the cleanup fixed points.
    let mut pending = Pending::default();
    apply(
        &mut editing(&mut pending, "prove-early-bounds", prove_bounds),
        root,
        ctx,
        &mut analyses,
    )?;
    apply(
        &mut pass("specialize-numeric-domains", crate::facts::specialize),
        root,
        ctx,
        &mut analyses,
    )?;
    apply(&mut inline(&mut pending), root, ctx, &mut analyses)?;
    apply(
        &mut editing(&mut pending, "promote-arguments", |root, ctx, _| {
            crate::aggregates::promote_arguments(root, ctx)
        }),
        root,
        ctx,
        &mut analyses,
    )?;

    let mut cleanup = Passes::default();
    // The outer loop owns the fixed point. Run one worklist per round.
    cleanup.add_pass(PassWrapper::new("canonicalize", CanonicalizeRewrite));
    cleanup.add_pass(SCCPPass);
    cleanup.add_pass(pass("simplify-block-arguments", |root, ctx, _| {
        Ok(changed(crate::fold::simplify_block_arguments(root, ctx)))
    }));
    cleanup.add_pass(PassWrapper::new(
        "decompose-records",
        crate::aggregates::DecomposeRecords,
    ));
    cleanup.add_pass(pass("mem2reg", |op, ctx, analyses| {
        if has_locals(ctx, op) {
            Mem2RegPass.run(op, ctx, analyses)
        } else {
            Ok(PassResult::default())
        }
    }));
    cleanup.add_pass(DCEPass);
    cleanup.add_pass(pass("fold-counted-loops", |root, ctx, _| {
        Ok(changed(crate::counted_loops::fold(root, ctx)))
    }));
    cleanup.add_pass(SimplifyCFGPass);
    // Folding removes the calls and throws of branches a specialized argument rules out, and
    // shrinks inlined copies, which leaves more functions to inline.
    pending.local = crate::functions(root, ctx).into_iter().collect();
    let mut rounds = run_to_fixpoint(&mut cleanup, &mut pending, root, ctx, &mut analyses)?;

    // Reopen only the functions changed between fixed points.
    let mut rewrite = |name, step| {
        let mut p = editing(&mut pending, name, step);
        apply(&mut p, root, ctx, &mut analyses)
    };
    rewrite("reuse-unwraps", crate::unwraps::reuse_unwraps)?;
    rewrite("project-fulfilled", crate::facts::project_fulfilled)?;
    rewrite("normalize-json-copy", crate::json_copy::normalize_json_copy)?;
    rewrite("prove-bounds", prove_bounds)?;
    rounds += run_to_fixpoint(&mut cleanup, &mut pending, root, ctx, &mut analyses)?;

    {
        let facts = analyses.get_analysis::<crate::ProgramFacts>(root, ctx)?;
        crate::conversions::annotate(root, ctx, &facts);
    }
    let mut ownership = Passes::default();
    ownership.add_pass(pass("share-private-functions", crate::sharing::share));
    ownership.add_pass(pass("fuse-array-concats", |root, ctx, _| {
        Ok(changed(crate::append::fuse_arrays(root, ctx)))
    }));
    ownership.add_pass(pass("owned-append", crate::append::reuse));
    ownership.add_pass(PassWrapper::new(
        "scalar-characters",
        crate::characters::ScalarizeCharacters::default(),
    ));
    ownership.add_pass(DCEPass);
    ownership.add_pass(PassWrapper::new(
        "expand-append",
        crate::fast_paths::ExpandAppends::default(),
    ));
    ownership.add_pass(pass("split-functions", crate::outline::split_functions));
    ownership.add_pass(pass("assign-lifetimes", |root, ctx, analyses| {
        let effects = analyses.get_analysis::<crate::facts::ProgramFacts>(root, ctx)?;
        let mut result = PassResult::default();
        result.ir_changed = crate::lifetimes::assign(root, ctx, &effects);
        result.set_preserved::<crate::facts::ProgramFacts>();
        result.set_preserved::<crate::liveness::LiveValues>();
        result.set_preserved::<pliron::graph::dominance::DomInfo>();
        Ok(result)
    }));
    ownership.run(root, ctx, &mut analyses)?;
    // Sharing and splitting change operands and ranges.
    {
        let facts = analyses.get_analysis::<crate::ProgramFacts>(root, ctx)?;
        crate::conversions::annotate(root, ctx, &facts);
    }
    let mut measured = optimization_statistics(root, ctx);
    measured.cleanup_rounds = rounds;
    root.deref_mut(ctx)
        .attributes
        .set(STATISTICS.clone(), measured);
    if cfg!(any(test, debug_assertions)) {
        verify_operation(root, ctx)?;
    }
    Ok(analyses)
}

fn has_locals(ctx: &Context, function: Ptr<Operation>) -> bool {
    use pliron::linked_list::ContainsLinkedList;
    function.deref(ctx).get_region(0).iter(ctx).any(|block| {
        block
            .deref(ctx)
            .iter(ctx)
            .any(|op| Operation::is_op::<crate::LocalOp>(op, ctx))
    })
}

fn apply(
    pass: &mut dyn Pass,
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<IRStatus> {
    let result = Passes::run_pass(pass, root, ctx, analyses)?;
    analyses.retain_preserved(&result);
    Ok(result.ir_changed)
}

pub(crate) fn changed(status: impl Into<IRStatus>) -> PassResult {
    let mut result = PassResult::default();
    result.ir_changed = status.into();
    result
}

fn inline(pending: impl std::borrow::BorrowMut<Pending>) -> impl Pass {
    editing(pending, "inline-leaves", |root, ctx, _| {
        crate::aggregates::inline_leaves(root, ctx);
        Ok(())
    })
}

fn editing(
    mut pending: impl std::borrow::BorrowMut<Pending>,
    name: &'static str,
    step: fn(Ptr<Operation>, &mut Edits, &mut AnalysisManager) -> Result<()>,
) -> impl Pass {
    pass(name, move |root, ctx, analyses| {
        let mut edits = Edits::new(ctx, pending.borrow_mut());
        step(root, &mut edits, analyses)?;
        Ok(edits.result)
    })
}

pub(crate) fn pass(
    name: &'static str,
    transform: impl FnMut(Ptr<Operation>, &mut Context, &mut AnalysisManager) -> Result<PassResult>,
) -> impl Pass {
    struct Named<F>(&'static str, F);
    impl<F: FnMut(Ptr<Operation>, &mut Context, &mut AnalysisManager) -> Result<PassResult>> Pass
        for Named<F>
    {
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
    Named(name, transform)
}
