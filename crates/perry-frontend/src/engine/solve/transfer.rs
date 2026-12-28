use super::{InventoryId, log::Log};
use crate::engine::{
    relation::{Action, Binding, Flow},
    solve::{
        ExportRoot, Worklist,
        binding::Origin,
        events::Fact,
        export_root,
        member::Access,
        property::{Members, Part, Property, Provenance, Value},
        sites::Actuals,
        subscriptions::Subscriptions,
    },
    types::{IdxVec, InstanceId, OriginId, Ty, TypeListId, TypeTable},
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Descriptor(Part, Property),
    Value(Value),
}

impl Key {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns exported(self)))]
    fn project(self) -> Self {
        match self {
            Self::Descriptor(part, key) => Self::Descriptor(part, key.unresolved()),
            Self::Value(_) => self,
        }
    }
}

#[derive(Default)]
pub(super) struct Row {
    pub(super) keys: Log<Key>,
    exports: Log<Key>,
    consumers: Log<InventoryId>,
}

#[derive(Default)]
pub(crate) struct Transfer {
    pub(super) rows: IdxVec<InventoryId, Row>,
    jobs: Vec<(InventoryId, Key)>,
    #[cfg(test)]
    pub(crate) offers: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

#[derive(Clone, Copy)]
pub(super) struct Element {
    pub(super) object: OriginId,
    pub(super) slot: InventoryId,
}

#[derive(Clone, Copy)]
pub(super) struct ListResult {
    pub(super) params: TypeListId,
    pub(super) returned: Provenance,
    pub(super) layout: Ty,
    pub(super) element: Ty,
    pub(super) required: Ty,
}

pub(super) struct Effects<'a> {
    pub(super) seeds: &'a [(InventoryId, Value)],
    pub(super) rules: Rules<'a>,
}

pub(super) enum Rules<'a> {
    Body(Binding<'a, InventoryId>, &'a [Action]),
    Member(Access, &'a [Access], &'a TypeTable),
}

impl Rules<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.count()))]
    fn len(&self) -> usize {
        match self {
            Self::Body(_, xs) => xs.len(),
            Self::Member(_, xs, _) => xs.len(),
        }
    }
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).accepts(target), old(readers).ready(), ensures old(self).offered(*final(self), target, key), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    fn offer(
        &mut self,
        target: InventoryId,
        key: Key,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        #[cfg(test)]
        {
            self.offers += 1;
        }
        let row = &mut self.rows[target];
        if row.keys.insert(key) {
            readers.announce(ready, Fact::Inventory(target), None);
            let exported = key.project();
            if row.exports.insert(exported) {
                self.jobs.push((target, exported));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).settled(source), old(readers).ready(), ensures old(self).published(*final(self), source, key), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    pub(super) fn publish(
        &mut self,
        source: InventoryId,
        key: Key,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        self.offer(source, key, readers, ready);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).draining(*self, source, key), old(self).informs(*old(readers), old(ready)@, *self, *readers, ready@), decreases self.slack()))]
        while let Some((from, export)) = self.jobs.pop() {
            proof_decl! { let ghost popped = *self; }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant popped.serving(*self, from, export, i as int), old(self).informs(*old(readers), old(ready)@, *self, *readers, ready@)))]
            for i in 0..self.rows[from].consumers.len() {
                let target = self.rows[from].consumers.read(i);
                self.offer(target, export, readers, ready);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).settled(source), old(self).settled(target), old(readers).ready(), ensures old(self).attached(*final(self), source, target), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    pub(super) fn subscribe(
        &mut self,
        source: InventoryId,
        target: InventoryId,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        if self.rows[source].consumers.insert(target) {
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).replaying(*self, source, target, i as int), old(self).informs(*old(readers), old(ready)@, *self, *readers, ready@)))]
            for i in 0..self.rows[source].exports.len() {
                let key = self.rows[source].exports.read(i);
                self.publish(target, key, readers, ready);
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).stable(), old(self).settled(source), old(readers).ready(), ensures old(self).change(*final(self), None, Some((source,Key::Value(value)))), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    pub(super) fn seed(
        &mut self,
        source: InventoryId,
        value: Value,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        self.publish(source, Key::Value(value), readers, ready);
        proof_decl! { closure(*old(self), *self, None, Some((source,Key::Value(value)))); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires old(self).accepts_rules(*rules), i < rules.count(),old(readers).ready(), ensures old(self).executed(*final(self),*rules,i as int,ok),old(self).informs(*old(readers),old(ready)@,*final(self),*final(readers),final(ready)@)))]
    #[must_use]
    fn apply_summary(
        &mut self,
        rules: &Rules<'_>,
        i: usize,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) -> bool {
        let flow = match rules {
            Rules::Body(binding, actions) => match binding.apply_summary(actions[i]) {
                None => return false,
                Some(f) => f,
            },
            Rules::Member(site, peers, types) => match site.connect(peers[i], types) {
                None => return true,
                Some(f) => f,
            },
        };
        proof_decl! { assert(rules.edge(i as int,flow.source,flow.target)); }
        self.subscribe(flow.source, flow.target, readers, ready);
        proof_decl! { closure(*old(self), *self, Some((flow.source,flow.target)), None); }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(), old(self).settled(slot), old(readers).ready(), ensures old(self).observed(*final(self),slot,out), final(readers).ready(), final(readers).active_site == old(readers).active_site, forall |f:Fact| old(readers).readers(f).subset_of(#[trigger] final(readers).readers(f)), final(readers).readers(Fact::Inventory(slot)).contains(old(readers).current(owner))))]
    pub(super) fn observe(
        &mut self,
        slot: InventoryId,
        owner: InstanceId,
        readers: &mut Subscriptions,
    ) -> Evidence {
        readers.subscribe(owner, Fact::Inventory(slot), true);
        let keys = &mut self.rows[slot].keys;
        let result = match keys.len() {
            0 => Evidence::Pending,
            1 => match keys.read(0) {
                Key::Value(value) => Evidence::One(value),
                Key::Descriptor(..) => Evidence::Mixed,
            },
            _ => Evidence::Mixed,
        };
        proof_decl! {
            assert(self.edges() =~= old(self).edges());
            assert(self.values() =~= old(self).values());
        }
        result
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(),old(self).settled(pair.source),old(self).settled(pair.target),old(readers).ready(), ensures old(self).forwarded(*final(self),pair,out), old(self).informs(*old(readers),old(ready)@,*final(self),*final(readers),final(ready)@), final(readers).readers(Fact::Inventory(pair.source)).contains(old(readers).current(owner))))]
    pub(super) fn forward(
        &mut self,
        pair: Flow<InventoryId>,
        owner: InstanceId,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) -> Evidence {
        let binding = Binding {
            places: &[pair.target, pair.source],
            receiver: pair.target,
            result: pair.target,
            thrown: pair.target,
            escaped: pair.target,
        };
        if !self.apply_summary(
            &Rules::Body(binding, &[Action::Write(0, 1)]),
            0,
            readers,
            ready,
        ) {
            return Evidence::Mixed;
        }
        self.observe(pair.source, owner, readers)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(),old(self).settled(rows.source.slot),old(self).settled(rows.target.slot),old(readers).ready(), ensures old(self).lowered(*final(self),call,write,rows,out,*final(readers),owner), old(self).informs(*old(readers),old(ready)@,*final(self),*final(readers),final(ready)@)))]
    pub(super) fn element_type(
        &mut self,
        call: Actuals<'_>,
        write: Flow<Origin>,
        rows: Flow<Element>,
        owner: InstanceId,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) -> Option<Ty> {
        let pair = call.element_write(write)?;
        if pair.source != rows.source.object
            || pair.target != rows.target.object
            || (pair.source == pair.target) != (rows.source.slot == rows.target.slot)
        {
            return None;
        }
        let cells = Flow {
            source: rows.source.slot,
            target: rows.target.slot,
        };
        match self.forward(cells, owner, readers, ready) {
            Evidence::One(value) => Some(value.ty),
            Evidence::Pending | Evidence::Mixed => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(),old(self).settled(cell.slot),old(readers).ready(), ensures old(self).handoff(*final(self),owner,cell,result,out),final(readers).ready(), final(readers).readers(Fact::Inventory(cell.slot)).contains(old(readers).current(owner))))]
    pub(super) fn list_root(
        &mut self,
        owner: InstanceId,
        cell: Element,
        result: ListResult,
        readers: &mut Subscriptions,
    ) -> ExportRoot {
        let evidence = self.observe(cell.slot, owner, readers);
        let direct = match (result.returned, evidence) {
            (Provenance::Known(Members::One(object)), Evidence::One(value)) => {
                cell.object == object
                    && value.ty == result.element
                    && result.layout == result.required
            }
            _ => false,
        };
        export_root(owner, result.params, result.required, direct)
    }
}

impl Transfer {
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires old(self).inputs(e),old(readers).ready(), ensures ok == e.complete(e.rules.count() as int), ok ==> old(self).ran(*final(self),e,e.seeds.len() as int,e.rules.count() as int), old(self).informs(*old(readers),old(ready)@,*final(self),*final(readers),final(ready)@)))]
    pub(super) fn apply(
        &mut self,
        e: Effects<'_>,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) -> bool {
        proof_decl! { let ghost start = *self; }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant start.ran(*self,e,i as int,0),start.informs(*old(readers),old(ready)@,*self,*readers,ready@)))]
        for i in 0..e.seeds.len() {
            let (place, value) = e.seeds[i];
            proof_decl! { let ghost prior = *self; }
            self.seed(place, value, readers, ready);
            proof_decl! { start.add_seed(prior,*self,e,i as int); }
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant start.ran(*self,e,e.seeds.len() as int,i as int),start.informs(*old(readers),old(ready)@,*self,*readers,ready@)))]
        for i in 0..e.rules.len() {
            proof_decl! { let ghost prior = *self; }
            if !self.apply_summary(&e.rules, i, readers, ready) {
                return false;
            }
            proof_decl! { start.add_action(prior,*self,e,i as int); }
        }
        true
    }
}
