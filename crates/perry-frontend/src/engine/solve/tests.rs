use super::{
    member::{Access, Object, Port},
    property::{Part, Property, Selector},
    transfer::Input,
    *,
};
use crate::engine::types::OriginId;
use std::collections::VecDeque;

pub(super) fn owner() -> InstanceId {
    IdxVec::<InstanceId, ()>::default().next_id()
}

impl Kernel {
    pub(super) fn values(&mut self, slot: InventoryId) -> Vec<Value> {
        let mut out = Vec::new();
        self.rows
            .collect(slot, owner(), &mut Default::default(), &mut out);
        out
    }

    pub(super) fn add(&mut self, slot: InventoryId, value: Value) {
        self.seed(slot, Input::Supplied(value));
    }

    pub(super) fn edge(&mut self, source: InventoryId, target: InventoryId) {
        self.rows
            .subscribe(source, target, &mut self.readers, &mut self.ready);
    }

    pub(super) fn wave(&mut self) -> VecDeque<Reader> {
        let mut out = VecDeque::new();
        self.ready.drain(&mut out);
        out
    }

    pub(super) fn access(
        &mut self,
        types: &TypeTable,
        object: Object,
        property: Selector,
        port: Port,
    ) {
        self.rows.register(
            &mut self.history,
            Access {
                object,
                property,
                port,
            },
            types,
            &mut self.readers,
            &mut self.ready,
        );
    }

    pub(super) fn data(
        &mut self,
        types: &TypeTable,
        object: OriginId,
        property: Property,
        port: Port,
    ) {
        self.access(
            types,
            Object::Local(object),
            Selector::Member(Part::Data, property),
            port,
        );
    }
}
