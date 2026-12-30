//! The writes of each expression, which end the guards that a later read relies on.
use super::*;
use crate::engine::types::ExprIdx;
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct SiteWrites {
    own: Vec<Write>,
    /// The calls that the expression waits for.
    pub(super) calls: Vec<usize>,
}

/// Calls of later jobs have no expression.
pub(super) type Writes = BTreeMap<(InstanceId, Option<ExprIdx>), SiteWrites>;

impl<'h> Solver<'h, '_> {
    pub(super) fn record_write(&mut self, inst: InstanceId, site: Option<ExprIdx>, write: Write) {
        let own = &mut self.writes.entry((inst, site)).or_default().own;
        if !own.contains(&write) {
            own.push(write);
            self.facts.mark(Fact::Writes(inst));
        }
        if let Write::Local(id) = write
            && !(self.index.locals.row(id)).is_some_and(|local| local.captured())
        {
            return;
        }
        let mut added = effects::Added::default();
        self.effects
            .include(inst, (write, self.job_of(site)), &mut added);
        self.publish_writes(added);
    }

    /// When the current instance reaches `site`.
    pub(super) fn job_of(&self, site: Option<ExprIdx>) -> When {
        if site.is_none() || self.guards.suspended {
            When::InLaterJob
        } else {
            When::BeforeReturn
        }
    }

    fn invalidate_at(
        &mut self,
        inst: InstanceId,
        sites: impl std::ops::RangeBounds<(InstanceId, Option<ExprIdx>)>,
    ) {
        if self.guards.is_empty() {
            return;
        }
        let mut writes = Vec::new();
        for (_, row) in self.writes.range(sites) {
            writes.extend(row.own.iter().copied());
            for &id in &row.calls {
                let call = self.effects.call(id);
                (self.facts.subscriptions).read(inst, Fact::Effects(call.callee));
                let callee = self.effects.before_return(call.callee).iter();
                writes.extend(callee.filter_map(|&write| call.import(write)));
            }
        }
        writes.dedup();
        let mut guards = std::mem::take(&mut self.guards);
        for write in writes {
            if let Write::Local(id) = write {
                guards.invalidate_binding(id);
                continue;
            }
            guards.invalidate_writes(|root, path, tag| {
                let local = root.and_then(|id| self.index.locals.row(id));
                let rebound = write == Write::Reentry
                    && local.is_some_and(|local| {
                        local.can_change_during_reentry(self.instances[inst].template)
                    });
                rebound || self.overwrites_path(inst, root, path.iter().copied().chain(tag), write)
            });
        }
        self.guards = guards;
    }

    /// A loop back edge or an exceptional exit can bypass the guards at a write.
    pub(super) fn invalidate_writes(&mut self, inst: InstanceId, stmt: &'h Stmt) {
        if self.guards.is_empty() {
            return;
        }
        let ranges = &self.index.expressions.write_ranges;
        let Some(sites) = ranges.get(&std::ptr::from_ref(stmt)) else {
            return;
        };
        let (start, end) = (sites.start, sites.end);
        self.facts.subscriptions.read(inst, Fact::Writes(inst));
        self.invalidate_at(inst, (inst, Some(start))..(inst, Some(end)));
    }

    pub(super) fn finish_writes(&mut self, inst: InstanceId, site: ExprIdx, expr: &'h Expr) {
        let write = match expr {
            Expr::LocalSet(..) if self.index.locals.is_release(expr) => return,
            Expr::LocalSet(id, _) | Expr::Update { id, .. } => Some(Write::Local(*id)),
            Expr::StaticFieldSet { .. } => match self.index.expressions.static_field(expr) {
                Some((local, _)) => {
                    let id = self.index.locals.rows[local].id;
                    self.guards.mark_assigned(id);
                    Some(Write::Local(id))
                }
                None => Some(Write::Reentry),
            },
            Expr::Await(..) => Some(Write::Reentry),
            _ => None,
        };
        self.guards.suspended |= matches!(expr, Expr::Await(..));
        if let Some(write) = write {
            self.record_write(inst, Some(site), write);
        }
        let point = (inst, Some(site));
        self.invalidate_at(inst, point..=point);
        let assigned = match (expr, hir_compat::Reference::of(expr)) {
            (Expr::LocalSet(id, value), _) => {
                Some((crate::narrowing::Path::local(*id), value.as_ref()))
            }
            (
                _,
                Some(hir_compat::Reference {
                    object,
                    key: hir_compat::MemberKey::Named(name, _),
                    access: hir_compat::Access::Assign(value),
                }),
            ) if !self.calls_accessor(inst, expr) => {
                crate::narrowing::path(object).map(|path| (path.field(name), value))
            }
            _ => None,
        };
        if let Some((path, value)) = assigned {
            let ty = self.operand(value);
            // An unresolved assignment contributes no value yet. Replaying
            // the body reconstructs these guards when its operand grows.
            for state in [Absence::Null, Absence::Undefined] {
                if ty == Ty::BOTTOM || !self.types.may_be_absent(ty, state) {
                    self.guards.exclude(path.clone(), state);
                }
            }
        }
        if let Expr::LocalSet(id, value) = expr {
            let ty = self.operand(value);
            let tag = self.types.typeof_tag(ty);
            self.guards.assigned(
                *id,
                value,
                || self.index.expressions.literal(value),
                tag.filter(|tag| *tag != "object"),
            );
            if self
                .index
                .locals
                .row(*id)
                .is_some_and(|info| info.infers_assignments())
            {
                self.guards.mark_assigned(*id);
            }
        }
    }
}
