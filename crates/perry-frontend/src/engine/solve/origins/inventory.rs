//! Descriptor facts move from a caller's origin to a callee that inspects it.
use super::*;
use crate::engine::types::InventoryId;

mod elements;
mod graph;
mod log;
mod transfer;
use transfer::{Row, Transfer};

type Key = (Part, Property);

pub(super) use graph::Inventories;
#[derive(Clone, Copy)]
pub(in crate::engine::solve) struct PropertyReads {
    pub(super) empty: bool,
    pub(in crate::engine::solve) deferred: Members,
    pub(in crate::engine::solve) missing: Option<Provenance>,
}

#[derive(Default)]
pub(in crate::engine::solve) struct ShapeReads {
    pub(in crate::engine::solve) chain: Option<Provenance>,
    pub(in crate::engine::solve) reads: Option<PropertyReads>,
    inventory: [Option<Box<[Key]>>; 2],
    pub(super) projections: FxHashMap<Selector, (Provenance, Members)>,
}

pub(super) struct Inspection<'a> {
    pub(super) keys: &'a [Key],
    types: &'a TypeTable,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Parts(u8);

impl Parts {
    pub(crate) fn single(part: Part) -> Self {
        Self(1 << part as u8)
    }

    pub(crate) fn has(self, part: Part) -> bool {
        self.0 & Self::single(part).0 != 0
    }

    pub(crate) fn include(&mut self, part: Part) {
        self.0 |= Self::single(part).0;
    }

    pub(crate) fn reflects_field(self, part: Part) -> bool {
        match part {
            Part::Data => self.has(Part::Data),
            _ => self.has(Part::Getter) || self.has(Part::Setter),
        }
    }
}

impl Inspection<'_> {
    pub(super) fn parts(&self, key: Property) -> Parts {
        let mut found = Parts::default();
        for &(part, name) in self.keys {
            if key.overlaps(name, self.types) {
                found.include(part);
            }
        }
        found
    }
}

impl Solver<'_, '_> {
    pub(super) fn inspect_properties(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        kind: Inventory,
    ) -> Inspection<'_> {
        let i = kind as usize;
        let cache = self.facts.subscriptions.read_cache(reader);
        if cache
            .get(&bases)
            .is_none_or(|row| row.inventory[i].is_none())
        {
            let (sources, unknown) = self.inventory_sources(reader, bases, kind);
            let mut keys = PropertySet::default();
            keys.extend(unknown);
            let mut members = sources.walk();
            while let Some(source) = members.next(&self.facts.origins.sets) {
                let id = self.request_inventory(source, kind);
                self.facts
                    .subscriptions
                    .project(reader, Fact::Inventory(id));
                keys.extend(
                    self.facts.origins.inventories.transfer.rows[id]
                        .keys
                        .iter()
                        .filter_map(|k| match k {
                            transfer::Key::Descriptor(part, key) => Some((part, key)),
                            transfer::Key::Value(_) => None,
                        }),
                );
            }
            let entry = self.facts.subscriptions.cache.entry(bases).or_default();
            entry.inventory[i] = Some(keys.into_iter().collect());
        }
        Inspection {
            keys: self.facts.subscriptions.cache[&bases].inventory[i]
                .as_deref()
                .unwrap(),
            types: self.types,
        }
    }

    fn inventory_sources(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        kind: Inventory,
    ) -> (Members, Option<Key>) {
        match kind {
            Inventory::Own => (
                bases.members(),
                bases.is_open().then_some((Part::Data, Property::Any)),
            ),
            Inventory::Accessors => (self.lookup_chain(reader, bases).members(), None),
        }
    }

    fn request_inventory(&mut self, source: OriginId, kind: Inventory) -> InventoryId {
        let (id, fresh) = self.facts.origins.inventories.register(source, kind);
        if !fresh {
            return id;
        }
        self.facts.bump_origin_rev(Fact::Origin(source));
        let delivery = self.facts.subscriptions.delivery(Fact::Origin(source));
        let mut cursor = Cursor::All(self.facts.origins.objects[source].slots);
        while let Some((selector, _)) = cursor.entry(&self.facts.origins.slots) {
            if let Selector::Member(part, name) = selector
                && kind.includes(part)
            {
                self.facts.publish_key(id, (part, name));
            }
        }
        let object = &self.facts.origins.objects[source];
        if object.accepts_caller_properties(delivery) {
            if !matches!(object.name, Origin::Invoke(_)) {
                self.facts.publish(source);
            }
            self.facts.mark(Fact::Origin(source));
        }
        if kind == Inventory::Accessors {
            self.class_properties(source, |s, part, name, _| {
                if kind.includes(part) {
                    s.facts.publish_key(id, (part, name));
                }
            });
        }
        id
    }
}
