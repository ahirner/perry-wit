//! A changed function needs local simplification and a fresh summary before inlining.
use crate::{
    block_operations,
    calls::{CallOp, is_async},
    contracts::OperationKind,
};
use pliron::{
    builtin::ops::FuncOp,
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    identifier::Identifier,
    irbuild::IRStatus,
    op::{Op, op_cast},
    operation::Operation,
    pass::PassResult,
    result::Result,
};

#[derive(Default)]
pub(crate) struct Pending {
    pub(crate) local: pliron::utils::table::ISet<FuncOp>,
    summaries: pliron::utils::table::HMap<FuncOp, InlineBody>,
}

impl Pending {
    #[cfg(test)]
    pub(crate) fn all(root: Ptr<Operation>, ctx: &Context) -> Self {
        Self {
            local: crate::functions(root, ctx).into_iter().collect(),
            ..Self::default()
        }
    }

    pub(crate) fn changed(&mut self, f: FuncOp) {
        self.summaries.remove(&f);
        self.local.insert(f);
    }
}

pub(crate) struct Edits<'a> {
    ctx: &'a mut Context,
    pending: &'a mut Pending,
    result: PassResult,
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

    pub(crate) fn into_result(self) -> PassResult {
        self.result
    }

    pub(crate) fn invalidate(&self, analyses: &mut pliron::pass::AnalysisManager) {
        analyses.retain_preserved(&self.result);
    }

    pub(crate) fn preserve_dominance(&mut self) {
        self.result.set_preserved::<DomInfo>();
    }

    pub(crate) fn summary(&mut self, f: FuncOp) -> &InlineBody {
        self.pending
            .summaries
            .entry(f)
            .or_insert_with(|| InlineBody::new(self.ctx, f))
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
    crate::attrs::attribute(ctx, root, &STATISTICS).unwrap_or_default()
}

/// No callee above this size is inlined.
const LIMIT: usize = 64;

pub(crate) struct InlineBody {
    pub(crate) calls: Vec<(Identifier, Option<Ptr<Operation>>)>,
    pub(crate) leaf: Option<(usize, bool)>,
}

impl InlineBody {
    fn new(ctx: &Context, function: FuncOp) -> Self {
        let mut calls = Vec::new();
        let mut candidate = !is_async(ctx, &function);
        let mut returns = false;
        let mut throws = false;
        let mut size = 0;
        for (_, op) in block_operations(ctx, &function) {
            if let Some(name) = crate::calls::callee(ctx, op) {
                calls.push((name, Operation::is_op::<CallOp>(op, ctx).then_some(op)));
                candidate = false;
            }
            if !candidate {
                continue;
            }
            size += 1;
            candidate = size <= LIMIT && op.deref(ctx).num_regions() == 0;
            let dynamic = Operation::get_op_dyn(op, ctx);
            if let Some(semantics) =
                op_cast::<dyn crate::contracts::PrimitiveSemantics>(dynamic.as_ref())
            {
                let kind = semantics.kind(ctx);
                match kind {
                    OperationKind::Await
                    | OperationKind::Timer
                    | OperationKind::PromisePending
                    | OperationKind::PromiseSettle(_)
                    | OperationKind::Foreign(_) => candidate = false,
                    OperationKind::Return => returns = true,
                    _ => {}
                }
                throws |= semantics.may_throw(ctx);
            }
        }
        // Without a return the caller's continuation would become unreachable.
        Self {
            calls,
            leaf: (candidate && returns).then_some((size, throws)),
        }
    }
}
