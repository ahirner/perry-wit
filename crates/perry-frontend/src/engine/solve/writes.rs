use super::effects::Call;
use super::*;
use crate::engine::types::ExprIdx;
use std::{collections::BTreeMap, rc::Rc};

#[derive(Default)]
pub(super) struct SiteWrites {
    own: Vec<(Write, Option<LocalId>)>,
    pub(super) calls: Vec<Rc<Call>>,
}

pub(super) type At = (InstanceId, Option<ExprIdx>);
pub(super) type Writes = BTreeMap<At, SiteWrites>;

impl<'h> Solver<'h, '_> {
    pub(super) fn record_write(
        &mut self,
        at @ (inst, site): At,
        root: Option<LocalId>,
        write: Write,
    ) {
        let own = &mut self.writes.entry(at).or_default().own;
        if !own.contains(&(write, root)) {
            own.push((write, root));
            self.facts.mark(Fact::Writes(inst));
        }
        if let Write::Local(id) = write
            && !(self.index.locals.row(id)).is_some_and(|local| local.captured())
        {
            return;
        }
        let added = self
            .effects
            .include(vec![(inst, (write, self.job_of(site)))]);
        self.publish_effects(added);
    }

    pub(super) fn job_of(&self, site: Option<ExprIdx>) -> When {
        if site.is_none() || self.guards.suspended() {
            When::InLaterJob
        } else {
            When::BeforeReturn
        }
    }

    fn invalidate_at(&mut self, inst: InstanceId, sites: impl std::ops::RangeBounds<At>) {
        if self.guards.is_empty() {
            return;
        }
        let mut writes = Vec::new();
        let mut imported = Vec::new();
        for (_, row) in self.writes.range(sites) {
            writes.extend(row.own.iter().copied());
            for call in &row.calls {
                self.facts.listen(inst, Fact::Effects(call.callee));
                let effects = self.effects.all(call.callee).iter();
                let before_return = effects.filter(|(_, when)| *when == When::BeforeReturn);
                for &effect in before_return {
                    call.import(effect, &mut imported);
                }
            }
        }
        writes.dedup();
        imported.dedup_by_key(|(_, (write, _))| *write);
        let indirect = imported.into_iter().map(|(_, (write, _))| (write, None));
        let mut guards = std::mem::take(&mut self.guards);
        for (write, receiver) in writes.into_iter().chain(indirect) {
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
                rebound
                    || self.overwrites_path(
                        inst,
                        root,
                        path.iter().copied().chain(tag),
                        write,
                        receiver,
                    )
            });
        }
        self.guards = guards;
    }

    pub(super) fn invalidate_writes(&mut self, inst: InstanceId, stmt: &'h Stmt) {
        if self.guards.is_empty() {
            return;
        }
        let ranges = &self.index.expressions.write_ranges;
        let Some(sites) = ranges.get(&std::ptr::from_ref(stmt)) else {
            return;
        };
        let (start, end) = (sites.start, sites.end);
        self.facts.listen(inst, Fact::Writes(inst));
        self.invalidate_at(inst, (inst, Some(start))..(inst, Some(end)));
    }

    pub(super) fn finish_writes(&mut self, inst: InstanceId, site: ExprIdx, expr: &'h Expr) {
        let write = match expr {
            Expr::LocalSet(..) if self.index.locals.is_release(expr) => return,
            Expr::LocalSet(id, _) | Expr::Update { id, .. } => Some(Write::Local(*id)),
            Expr::StaticFieldSet { .. } => match self.index.expressions.static_field(expr) {
                Some((local, _)) => {
                    let id = self.index.local(local).id;
                    self.guards.mark_assigned(id);
                    Some(Write::Local(id))
                }
                None => Some(Write::Reentry),
            },
            Expr::Await(..) => Some(Write::Reentry),
            _ => None,
        };
        if matches!(expr, Expr::Await(..)) {
            self.guards.suspend();
        }
        if let Some(write) = write {
            self.record_write((inst, Some(site)), None, write);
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
                .is_some_and(|info| info.starts_undefined())
            {
                self.guards.mark_assigned(*id);
            }
        }
    }
}
