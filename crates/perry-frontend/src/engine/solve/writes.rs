//! A caller observes a substituted write at the expression that ran it.
//! One callback summary can be reached from more than one such expression.
use super::origins::Property;
use super::*;
use crate::engine::types::{ExprIdx, InvocationId, OriginId};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Point {
    Expression(InstanceId, ExprIdx),
    Invocation(InvocationId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Write {
    Property(Option<OriginId>, Property),
    Reentry,
    Local(LocalId),
    Call(InvocationId),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Delivery {
    Immediate,
    Queued,
}

#[derive(Default)]
pub(super) struct WriteEffects {
    entries: BTreeMap<Point, Vec<Write>>,
    earliest: rustc_hash::FxHashMap<Fact, Delivery>,
    pub(super) invoking: indexmap::IndexSet<InvocationId, rustc_hash::FxBuildHasher>,
    pub(super) active: Option<InvocationId>,
}

impl WriteEffects {
    pub(super) fn may_write(&self, fact: Fact) -> bool {
        self.earliest.contains_key(&fact)
    }

    pub(super) fn immediate(&self, slot: LocId) -> bool {
        self.earliest.get(&Fact::Storage(slot)) == Some(&Delivery::Immediate)
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn record_write(&mut self, inst: InstanceId, site: ExprIdx, write: Write) {
        let point = self
            .writes
            .active
            .map_or(Point::Expression(inst, site), Point::Invocation);
        let entries = self.writes.entries.entry(point).or_default();
        if !entries.contains(&write) {
            entries.push(write);
            self.facts.mark(Fact::Effects(inst));
        }
    }

    pub(super) fn record_effect(&mut self, inst: InstanceId, write: Write) {
        if self.guards.execution != Execution::Deferred
            && let Some(site) = self.generated_site(inst)
        {
            self.record_write(inst, site, write);
        }
    }

    pub(super) fn record_timing(&mut self, fact: Fact) {
        let next = match self.guards.execution {
            Execution::Initial => Delivery::Immediate,
            Execution::Resumed | Execution::Deferred => Delivery::Queued,
        };
        if self
            .writes
            .earliest
            .get(&fact)
            .is_some_and(|&old| old <= next)
        {
            return;
        }
        self.writes.earliest.insert(fact, next);
        self.facts.mark(fact);
    }

    pub(super) fn can_change(&self, fact: Fact) -> bool {
        match self.writes.earliest.get(&fact) {
            None => false,
            Some(Delivery::Immediate) => true,
            Some(Delivery::Queued) => self.guards.execution != Execution::Initial,
        }
    }

    pub(super) fn import_effect<R>(
        &mut self,
        slot: LocId,
        apply: impl FnOnce(&mut Self) -> R,
    ) -> R {
        if self.writes.immediate(slot) {
            apply(self)
        } else {
            self.defer_effects(apply)
        }
    }

    pub(super) fn defer_effects<R>(&mut self, apply: impl FnOnce(&mut Self) -> R) -> R {
        let saved = std::mem::replace(&mut self.guards.execution, Execution::Deferred);
        let result = apply(self);
        self.guards.execution = saved;
        result
    }

    fn invalidate_at(&mut self, inst: InstanceId, range: impl std::ops::RangeBounds<Point>) {
        if self.guards.is_empty() {
            return;
        }
        let mut pending = indexmap::IndexSet::<_, rustc_hash::FxBuildHasher>::default();
        for (_, writes) in self.writes.entries.range(range) {
            pending.extend(writes.iter().copied());
        }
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
                    if let Some(writes) = self.writes.entries.get(&Point::Invocation(call)) {
                        pending.extend(writes.iter().copied());
                    }
                }
                Write::Local(id) => guards.invalidate_binding(id),
                Write::Reentry | Write::Property(..) => {
                    guards.invalidate_writes(|id, path, tag| {
                        let rebinding = write == Write::Reentry
                            && self.index.locals.row(id).is_some_and(|info| {
                                info.can_change_during_reentry(self.instances[inst].template)
                            });
                        rebinding
                            || (!path.is_empty() || tag.is_some())
                                && self.overwrites_path(
                                    inst,
                                    id,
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
        self.subscriptions.read(inst, Fact::Effects(inst));
        self.invalidate_at(
            inst,
            Point::Expression(inst, sites.start)..Point::Expression(inst, sites.end),
        );
    }

    pub(super) fn finish_writes(&mut self, inst: InstanceId, site: ExprIdx, expr: &'h Expr) {
        let write = match expr {
            Expr::LocalSet(..) if self.index.locals.is_release(expr) => return,
            Expr::LocalSet(id, _) | Expr::Update { id, .. } => Some(Write::Local(*id)),
            Expr::StaticFieldSet { .. } => {
                if let Some((local, _)) = self.index.expressions.static_field(expr) {
                    self.guards.mark_assigned(self.index.locals.rows[local].id);
                }
                Some(Write::Property(None, Property::Any))
            }
            Expr::Await(..) => {
                self.guards.execution = Execution::Resumed;
                Some(Write::Reentry)
            }
            _ => None,
        };
        if let Some(write) = write {
            self.record_write(inst, site, write);
        }
        let point = Point::Expression(inst, site);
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
        if let Expr::LocalSet(id, value) = expr {
            let tag = self.types.typeof_tag(self.ctx, self.operand(value).ty);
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
