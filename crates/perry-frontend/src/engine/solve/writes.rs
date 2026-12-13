//! Guard invalidation at assignment and call sites.
use super::*;
use crate::engine::plans::LoopSite;
use crate::engine::types::ExprIdx;
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Write {
    Heap,
    Reentry,
    Local(LocalId),
}

impl Write {
    fn invalidate(self, guards: &mut crate::narrowing::Guards<'_>, index: &ModuleIndex<'_>) {
        match self {
            Self::Heap | Self::Reentry => guards.invalidate_heap(|id| {
                self == Self::Reentry
                    && index
                        .locals
                        .row(id)
                        .is_some_and(|info| info.flags.contains(LocalFlags::WRITTEN_FROM_CLOSURE))
            }),
            Self::Local(id) => guards.assign(id),
        }
    }
}

pub(super) type WriteEffects = BTreeSet<(InstanceId, ExprIdx, Write)>;

impl<'h> Solver<'h, '_> {
    pub(super) fn record_write(&mut self, inst: InstanceId, site: ExprIdx, write: Write) {
        if self.writes.insert((inst, site, write)) {
            self.facts.mark(Fact::Effects(inst));
        }
    }

    pub(super) fn invalidate_writes(
        &mut self,
        s: &mut EvalState<'h>,
        body: &'h [Stmt],
        test: Option<&'h Expr>,
    ) {
        let expressions = &self.index.expressions;
        if s.guards.depth() == 0 {
            return;
        }
        let Some(sites) = LoopSite::of(body, test).and_then(|key| expressions.loops.get(&key))
        else {
            return;
        };
        // The loop header can precede discovery of a write on the back edge.
        self.subscriptions.read(s.inst, Fact::Effects(s.inst));
        for &(_, _, write) in self
            .writes
            .range((s.inst, sites.start, Write::Heap)..(s.inst, sites.end, Write::Heap))
        {
            write.invalidate(&mut s.guards, self.index);
        }
    }

    pub(super) fn finish_writes(&mut self, s: &mut EvalState<'h>, site: ExprIdx, expr: &'h Expr) {
        let write = match expr {
            Expr::LocalSet(..) if self.index.locals.is_release(expr) => return,
            Expr::LocalSet(id, _) | Expr::Update { id, .. } => Some(Write::Local(*id)),
            Expr::StaticFieldSet { .. } => {
                if let Some((local, _)) = self.index.expressions.static_field(expr) {
                    s.guards.initialize(self.index.locals.rows[local].id);
                }
                Some(Write::Heap)
            }
            Expr::Await(..) => Some(Write::Reentry),
            _ => hir_compat::Reference::of(expr)
                .filter(|r| r.writes())
                .map(|_| Write::Heap),
        };
        if let Some(write) = write {
            self.record_write(s.inst, site, write);
        }
        if s.guards.depth() != 0 {
            for &(_, _, write) in self
                .writes
                .range((s.inst, site, Write::Heap)..=(s.inst, site, Write::Local(LocalId::MAX)))
            {
                write.invalidate(&mut s.guards, self.index);
            }
        }
        if let Expr::LocalSet(id, value) = expr {
            let tag = self.types.typeof_tag(self.ctx, self.operand(value).ty);
            s.guards.assigned(
                *id,
                value,
                || self.index.expressions.literal(value),
                tag.filter(|tag| *tag != "object"),
            );
            if self
                .index
                .locals
                .row(*id)
                .is_some_and(|info| info.flags.contains(LocalFlags::INFERRED_DEFERRED))
            {
                s.guards.initialize(*id);
            }
        }
    }
}
