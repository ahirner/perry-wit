//! A caller observes a substituted write at the expression that ran it.
//! One callback summary can be reached from more than one such expression.
use super::*;
use super::{origins::Property, property::Members};
use crate::engine::types::ExprIdx;
use std::collections::BTreeMap;

type PendingWrites = indexmap::IndexSet<Write, rustc_hash::FxBuildHasher>;

pub(super) type Writes = BTreeMap<(InstanceId, Point), Vec<Write>>;

impl<'h> Solver<'h, '_> {
    pub(super) fn record_write(&mut self, inst: InstanceId, point: Point, write: Write) {
        let entries = self.writes.entry((inst, point)).or_default();
        if !entries.contains(&write) {
            entries.push(write);
            self.facts
                .mark(Fact::Writes(Reader::at((inst, Some(point)))));
        }
    }

    pub(super) fn record_effect(&mut self, inst: InstanceId, write: Write) {
        if self.guards.execution == Execution::Deferred {
            return;
        }
        self.export_effect(inst, write);
        self.facts.subscriptions.check_reader(inst);
        if let Some((_, Some(point))) = self.facts.subscriptions.active_site {
            self.record_write(inst, point, write);
        } else if !self.guards.is_empty() {
            // Generated code without an expression site executes in the current body.
            let mut pending = PendingWrites::default();
            pending.insert(write);
            self.apply_writes(inst, pending);
        }
    }

    /// Tells the callers of a body what it writes before it first suspends.
    fn export_effect(&mut self, inst: InstanceId, write: Write) {
        let private = match write {
            // No caller has seen an object that the body creates.
            Write::Property(Provenance::Known(Members::One(id)), _) => self.facts.creates(inst, id),
            Write::Local(id) => (self.index.locals.row(id))
                .is_none_or(|local| local.owner == self.instances[inst].template),
            Write::Body(target) => target == inst,
            Write::Property(..) | Write::Call(_) | Write::Reentry => false,
        };
        if !private
            && self.guards.execution == Execution::Initial
            && self.effects.entry(inst).or_default().insert(write)
        {
            self.facts.mark(Fact::Effects(inst));
        }
    }

    pub(super) fn defer_effects<R>(&mut self, apply: impl FnOnce(&mut Self) -> R) -> R {
        let saved = std::mem::replace(&mut self.guards.execution, Execution::Deferred);
        let result = apply(self);
        self.guards.execution = saved;
        result
    }

    fn invalidate_at(
        &mut self,
        inst: InstanceId,
        range: impl std::ops::RangeBounds<(InstanceId, Point)>,
    ) {
        if self.guards.is_empty() {
            return;
        }
        let mut pending = PendingWrites::default();
        for (_, writes) in self.writes.range(range) {
            pending.extend(writes.iter().copied());
        }
        self.apply_writes(inst, pending);
    }

    fn apply_writes(&mut self, inst: InstanceId, mut pending: PendingWrites) {
        if pending.is_empty() {
            return;
        }
        let mut guards = std::mem::take(&mut self.guards);
        self.guards.execution = guards.execution;
        for index in 0.. {
            let Some(&write) = pending.get_index(index) else {
                break;
            };
            match write {
                Write::Call(call) => {
                    self.facts
                        .subscriptions
                        .read(inst, Fact::Writes(Reader::Callback(call)));
                    let owner = self.facts.origins.caller(call);
                    if let Some(writes) = self.writes.get(&(owner, Point::Invocation(call))) {
                        pending.extend(writes.iter().copied());
                    }
                }
                Write::Body(target) => {
                    self.facts.subscriptions.read(inst, Fact::Effects(target));
                    if let Some(writes) = self.effects.get(&target) {
                        pending.extend(writes.iter().copied());
                    }
                }
                Write::Local(id) => guards.invalidate_binding(id),
                Write::Reentry | Write::Property(..) => {
                    guards.invalidate_writes(|root, path, tag| {
                        let local = root.and_then(|id| self.index.locals.row(id));
                        let rebinding = write == Write::Reentry
                            && local.is_some_and(|info| {
                                info.can_change_during_reentry(self.instances[inst].template)
                            });
                        rebinding
                            || (!path.is_empty() || tag.is_some())
                                && self.overwrites_path(
                                    inst,
                                    root,
                                    path.iter().copied().chain(tag),
                                    write,
                                )
                    })
                }
            }
        }
        self.guards = guards;
    }

    pub(super) fn invalidate_writes(&mut self, inst: InstanceId, stmt: &'h Stmt) {
        if self.guards.is_empty() {
            return;
        }
        let Some(sites) = self
            .index
            .expressions
            .write_ranges
            .get(&std::ptr::from_ref(stmt))
        else {
            return;
        };
        // A loop back edge or exceptional exit can bypass the guards at a write.
        self.facts
            .subscriptions
            .read(inst, Fact::Writes(Reader::Body(inst)));
        self.invalidate_at(
            inst,
            (inst, Point::Expression(sites.start))..(inst, Point::Expression(sites.end)),
        );
    }

    pub(super) fn finish_writes(&mut self, inst: InstanceId, site: ExprIdx, expr: &'h Expr) {
        let write = match expr {
            Expr::LocalSet(..) if self.index.locals.is_release(expr) => return,
            Expr::LocalSet(id, _) | Expr::Update { id, .. } => {
                self.export_effect(inst, Write::Local(*id));
                Some(Write::Local(*id))
            }
            Expr::StaticFieldSet { .. } => {
                if let Some((local, _)) = self.index.expressions.static_field(expr) {
                    self.guards.mark_assigned(self.index.locals.rows[local].id);
                }
                Some(Write::Property(Provenance::UNKNOWN, Property::Any))
            }
            Expr::Await(..) => {
                self.guards.execution = Execution::Resumed;
                Some(Write::Reentry)
            }
            _ => None,
        };
        if let Some(write) = write {
            self.record_write(inst, Point::Expression(site), write);
        }
        let point = (inst, Point::Expression(site));
        let replacement = match hir_compat::Reference::of(expr) {
            Some(hir_compat::Reference {
                object: Expr::LocalGet(id),
                key: hir_compat::MemberKey::Named(name, _),
                access: hir_compat::Access::Assign(value),
            }) if self.guards.stored(*id, name).is_some() => self
                .index
                .expressions
                .index(value)
                .map(|source| (*id, name, source)),
            _ => None,
        };
        self.invalidate_at(inst, point..=point);
        if let Some((id, name, source)) = replacement {
            self.guards.store(id, name, source);
        }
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
            let ty = self.operand(value).ty;
            // An unresolved assignment contributes no value yet. Replaying
            // the body reconstructs these guards when its operand grows.
            for state in [Absence::Null, Absence::Undefined] {
                if ty == Ty::BOTTOM || !self.types.may_be_absent(ty, state) {
                    self.guards.exclude(path.clone(), state);
                }
            }
        }
        if let Expr::LocalSet(id, value) = expr {
            let ty = self.operand(value).ty;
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
