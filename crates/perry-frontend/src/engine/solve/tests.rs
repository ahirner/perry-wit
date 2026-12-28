use super::{
    agenda::Input,
    fact::{Fact, Use},
    member::{Access, Object, Port},
    property::{Part, Property, Selector},
    *,
};
use crate::engine::types::OriginId;
use std::collections::VecDeque;

pub(super) fn owner() -> InstanceId {
    IdxVec::<InstanceId, ()>::default().next_id()
}

impl Kernel {
    #[cfg(test)]
    pub(super) fn finish(&mut self, types: &TypeTable) {
        self.rows.finish(&mut self.agenda, types);
    }

    pub(super) fn read(&mut self, slot: InventoryId, owner: InstanceId) -> transfer::Evidence {
        self.rows.observe(slot, Reader::Body(owner))
    }

    pub(super) fn values(&mut self, slot: InventoryId) -> Vec<Value> {
        self.rows.observe(slot, Reader::Body(owner()));
        self.rows.values(slot).collect()
    }

    pub(super) fn flush(&mut self) {
        self.finish(&TypeTable::new());
    }

    pub(super) fn members(&mut self, id: InstanceId, summary: &body::Summary, t: &TypeTable) {
        assert!(
            self.agenda
                .body_effects(&self.registers[id], &[], &summary.members)
        );
        self.finish(t);
    }

    pub(super) fn add(&mut self, slot: InventoryId, value: Value) {
        self.seed(slot, Input::Supplied(value));
        self.flush();
    }

    pub(super) fn edge(&mut self, source: InventoryId, target: InventoryId) {
        self.agenda.push(Fact::Consume(source, Use::Copy(target)));
        self.flush();
    }

    pub(super) fn wave(&mut self) -> VecDeque<Reader> {
        std::iter::from_fn(|| self.rows.take()).collect()
    }

    pub(super) fn access(
        &mut self,
        types: &TypeTable,
        object: Object,
        property: Selector,
        port: Port<InventoryId>,
    ) {
        self.agenda.push(Fact::Site(Access {
            object,
            property,
            port,
        }));
        self.finish(types);
    }

    pub(super) fn data(
        &mut self,
        types: &TypeTable,
        object: OriginId,
        property: Property,
        port: Port<InventoryId>,
    ) {
        self.access(
            types,
            Object::Local(object),
            Selector::Member(Part::Data, property),
            port,
        );
    }
}
