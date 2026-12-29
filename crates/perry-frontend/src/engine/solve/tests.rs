use super::{
    fact::{Datum, Fact, Use},
    member::{Access, Object, Port},
    property::{Part, Property, Selector},
    *,
};
use crate::engine::relation::OriginId;
use std::collections::VecDeque;

pub(super) fn owner() -> InstanceId {
    InstanceId(0)
}

impl Kernel {
    pub(super) fn slot(&mut self) -> Slot {
        self.fixture += 1;
        Slot((self.fixture, u32::MAX))
    }
    pub(super) fn object(&mut self) -> OriginId {
        OriginId(self.slot().0)
    }

    #[cfg(test)]
    pub(super) fn finish(&mut self, types: &TypeTable) {
        self.rows.finish(&mut self.agenda, types);
    }

    pub(super) fn read(&mut self, slot: Slot, owner: InstanceId, t: &TypeTable) -> index::Evidence {
        self.rows
            .observe(slot, Reader::Body(owner), t, &mut Vec::new())
    }

    pub(super) fn values(&mut self, slot: Slot) -> Vec<Value> {
        self.rows.values(slot).collect()
    }

    pub(super) fn flush(&mut self) {
        thread_local! { static TYPES:TypeTable=TypeTable::fixture(); }
        TYPES.with(|types| self.finish(types));
    }

    pub(super) fn members(&mut self, id: InstanceId, summary: &body::Summary, t: &TypeTable) {
        summary.instantiate(id, &mut self.agenda);
        self.finish(t);
    }

    pub(super) fn add(&mut self, slot: Slot, value: Value) {
        self.agenda.push(Fact::Publish(slot, Datum::Value(value)));
        self.flush();
    }

    pub(super) fn edge(&mut self, source: Slot, target: Slot) {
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
        port: Port<Slot>,
    ) {
        self.agenda.push(Fact::Site(Access {
            object,
            property,
            port,
        }));
        self.finish(types);
    }

    pub(super) fn element(&mut self, object: OriginId) -> Slot {
        let slot = self.slot();
        self.agenda.push(Fact::Site(Access {
            object: Object::Local(object),
            property: Selector::Member(Part::Data, Property::Element),
            port: Port::Read(slot),
        }));
        slot
    }

    pub(super) fn data(
        &mut self,
        types: &TypeTable,
        object: OriginId,
        property: Property,
        port: Port<Slot>,
    ) {
        self.access(
            types,
            Object::Local(object),
            Selector::Member(Part::Data, property),
            port,
        );
    }
}

#[test]
fn pending_order_for_reactivated_readers() {
    use super::{InstanceId, InvocationId, Reader};
    use perry_mir::worklist::Worklist;

    let a = Reader::Body(InstanceId(0));
    let b = Reader::Callback(InvocationId(0));
    let mut work = Worklist::default();
    work.insert(a);
    work.insert(b);
    for _ in 0..4096 {
        work.insert(a);
        work.insert(b);
    }
    assert_eq!(work.take(), Some(a));
    work.insert(a);
    assert_eq!(work.take(), Some(b));
    assert_eq!(work.take(), Some(a));
    assert_eq!(work.take(), None);
    work.insert(a);
    assert_eq!(work.take(), Some(a));
    assert_eq!(work.take(), None);
}
