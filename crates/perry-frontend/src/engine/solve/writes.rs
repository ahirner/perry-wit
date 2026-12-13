//! Guard invalidation at assignment and call sites, shared with lowering.
use super::*;
use crate::engine::plans::{Expressions, LoopSite};
use crate::engine::types::ExprIdx;
use std::collections::BTreeSet;

/// Only captures written at executing calls vary by specialization.
#[derive(Default)]
pub(crate) struct WriteEffects(BTreeSet<(InstanceId, ExprIdx, LocalId)>);

impl WriteEffects {
    pub(in crate::engine) fn loop_locals<'a>(
        &'a self,
        expressions: &'a Expressions<'_>,
        inst: InstanceId,
        body: &[Stmt],
        test: Option<&Expr>,
    ) -> impl Iterator<Item = LocalId> + 'a {
        let sites = LoopSite::of(body, test).and_then(|key| expressions.loops.get(&key));
        sites.into_iter().flat_map(move |sites| {
            let direct = expressions
                .assignments
                .range(sites.clone())
                .map(|(_, &id)| id);
            let captured = self
                .0
                .range((inst, sites.start, 0)..(inst, sites.end, 0))
                .map(|&(_, _, id)| id);
            direct.chain(captured)
        })
    }

    pub(in crate::engine) fn call_locals(
        &self,
        inst: InstanceId,
        site: ExprIdx,
    ) -> impl Iterator<Item = LocalId> + '_ {
        self.0
            .range((inst, site, 0)..=(inst, site, LocalId::MAX))
            .map(|&(_, _, id)| id)
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn call_write(&mut self, inst: InstanceId, site: ExprIdx, local: LocalIdx) {
        let id = self.index.locals.rows[local].id;
        if self.writes.0.insert((inst, site, id)) {
            self.facts.mark(Fact::Effects(inst));
        }
    }

    pub(super) fn invalidate_writes(
        &mut self,
        s: &mut EvalState<'h>,
        body: &'h [Stmt],
        test: Option<&'h Expr>,
    ) {
        if s.guards.depth() == 0 {
            return;
        }
        // The loop header can precede discovery of a write on the back edge.
        self.subscriptions.read(s.inst, Fact::Effects(s.inst));
        self.writes
            .loop_locals(&self.index.expressions, s.inst, body, test)
            .for_each(|id| s.guards.assign(id));
    }

    pub(super) fn invalidate_call(&self, s: &mut EvalState<'h>, site: ExprIdx) {
        if s.guards.depth() != 0 {
            self.writes
                .call_locals(s.inst, site)
                .for_each(|id| s.guards.assign(id));
        }
    }
}
