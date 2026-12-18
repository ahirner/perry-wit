//! Descriptor facts move from a caller's origin to a callee that inspects it.
use super::*;
use crate::engine::types::InventoryId;

mod graph;
mod transfer;
use transfer::{Descriptors, Input, Key, Keys};

pub(super) use graph::Inventories;
type Properties = Pool<PropertySpan, Key>;
type Projections = FxHashMap<(Provenance, Selector), (Provenance, Members)>;
pub(super) type ReadCache =
    subscriptions::Memo<FxHashMap<Provenance, ShapeReads>, Properties, Projections>;

#[derive(Clone, Copy)]
pub(in crate::engine::solve) struct PropertyReads {
    pub(in crate::engine::solve) deferred: Members,
    pub(in crate::engine::solve) missing: Option<Provenance>,
}

#[derive(Default)]
pub(in crate::engine::solve) struct ShapeReads {
    pub(in crate::engine::solve) chain: Option<Provenance>,
    pub(in crate::engine::solve) reads: Option<PropertyReads>,
    inventory: [Option<PropertySpan>; 2],
}

impl subscriptions::Cache for Properties {
    fn clear(&mut self) {
        Pool::clear(self);
    }
}

#[cfg(test)]
thread_local! {
    static KEY_PROBES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static ADMISSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Keys for PropertySet {
    type Hasher = FxBuildHasher;

    fn empty() -> Self {
        Self::default()
    }

    fn snapshot(&mut self) -> Self {
        self.clone()
    }

    fn offer(&mut self, key: Key) -> bool {
        self.insert(key)
    }

    fn entry(&self, index: perry_mir::worklist::Position) -> Option<Key> {
        #[cfg(test)]
        KEY_PROBES.set(KEY_PROBES.get() + 1);
        self.get_index(index.index()).copied()
    }
}

pub(super) struct Inspection<'a> {
    pub(super) keys: &'a [Key],
    types: &'a TypeTable,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Parts([bool; 3]);

impl Parts {
    pub(crate) fn single(part: Part) -> Self {
        let mut parts = Self([false; 3]);
        parts.include(part);
        parts
    }
    pub(crate) fn has(self, part: Part) -> bool {
        self.0[part as usize]
    }

    pub(crate) fn include(&mut self, part: Part) {
        self.0[part as usize] = true;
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
        let span = self.inventory_span(reader, bases, kind);
        Inspection {
            keys: &self.facts.subscriptions.cache.properties[span],
            types: self.types,
        }
    }

    fn inventory_span(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        kind: Inventory,
    ) -> PropertySpan {
        let cache = self.facts.subscriptions.read_cache(reader);
        if let Some(span) = cache
            .shapes
            .get(&bases)
            .and_then(|row| row.inventory[kind as usize])
        {
            return span;
        }
        let (sources, unknown) = self.inventory_sources(reader, bases, kind);
        let mut keys = PropertySet::default();
        keys.extend(unknown);
        let mut members = sources.walk();
        while let Some(source) = members.next(&self.facts.origins.sets) {
            let id = self.request_inventory(source, kind);
            self.facts
                .subscriptions
                .project(reader, Fact::Inventory(id));
            if let Some(fields) = &self.facts.origins.inventories.rows[id].keys.local {
                keys.extend(fields.iter().copied());
            }
        }
        let cache = self.facts.subscriptions.read_cache(reader);
        let span = cache.properties.extend(keys);
        cache.shapes.entry(bases).or_default().inventory[kind as usize] = Some(span);
        span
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
        let address = (source, kind);
        if let Some(id) = self.facts.origins.inventories.find(address) {
            return id;
        }
        let delivery = self.facts.subscriptions.delivery(Fact::Origin(source));
        let object = &self.facts.origins.objects[source];
        let mut cursor = Cursor::all(object.slots);
        let mut keys = Descriptors::default();
        while let Some((selector, _)) = cursor.entry(&self.facts.origins.slots) {
            if let Selector::Member(part, name) = selector
                && kind.includes(part)
            {
                keys.insert((part, name));
            }
        }
        if object.accepts_caller_properties(delivery) {
            if !matches!(object.name, Origin::Invoke(_)) {
                self.facts.publish(source);
            }
            self.facts
                .subscriptions
                .mark(&mut self.facts.pending, Fact::Origin(source));
        }
        if kind == Inventory::Accessors {
            self.class_properties(source, |_, part, name, _| {
                if kind.includes(part) {
                    keys.insert((part, name));
                }
            });
        }
        self.facts.origins.inventories.register(address, keys)
    }
}

#[test]
fn descriptor_work_tracks_the_image_and_retains_no_delivery_history() {
    for width in [8, 16, 32, 64, 128, 256] {
        for (height, late, distinct) in [
            (1, true, false),
            (width, false, false),
            (width, true, false),
            (width, false, true),
            (width, true, true),
        ] {
            let item = |i| {
                (
                    Data,
                    if distinct {
                        Property::Item(i)
                    } else {
                        Property::Argument(i)
                    },
                )
            };
            let mut facts = Facts::new(IdxVec::default());
            let owner = facts.origins.scopes.push(Scope::default());
            let source = facts.intern(Origin::Input(owner, Port::Receiver));
            let kind = Inventory::Own;
            let row_id = facts
                .origins
                .inventories
                .register((source, kind), Descriptors::default());
            KEY_PROBES.set(0);
            ADMISSIONS.set(0);
            for keys in [late, !late] {
                let count = if keys { height } else { width };
                for i in 0..count {
                    if keys {
                        let (part, key) = item(i);
                        facts.slot(Target::Named(source), Member(part, key));
                    } else {
                        let target = facts.intern(Origin::Input(owner, Port::Parameter(i)));
                        let target = facts
                            .origins
                            .inventories
                            .register((target, kind), Descriptors::default());
                        facts.propagate(row_id, Input::Inspection(target));
                    }
                }
            }
            let repeats = width * height;
            for _ in 0..repeats {
                facts.propagate(row_id, Input::Descriptor(item(0)));
            }
            let graph = &facts.origins.inventories;
            let source_row = &graph.rows[row_id];
            let expected: PropertySet = if distinct {
                (0..height).map(item).collect()
            } else {
                [(Data, Property::Any)].into_iter().collect()
            };
            let width = width as usize;
            let height = height as usize;
            let entries = source_row.keys.local.as_ref().unwrap();
            assert!(entries.iter().copied().eq((0..height as u32).map(item)));
            assert!(
                source_row
                    .keys
                    .visible_keys()
                    .unwrap()
                    .iter()
                    .eq(expected.iter())
            );
            assert_eq!(source_row.consumers.len(), width);
            assert!(graph.pending.is_empty());
            assert!(graph.batch.is_empty());
            for &target in &source_row.consumers {
                let row = &graph.rows[target];
                assert!(row.keys.local.as_ref().unwrap().iter().eq(expected.iter()));
            }
            let records: usize = graph
                .rows
                .iter()
                .map(|row| {
                    let transfer::Row {
                        keys: Descriptors { local, image },
                        consumers,
                        kind: _,
                    } = row;
                    consumers.len()
                        + [local, image]
                            .iter()
                            .filter_map(|s| s.as_ref())
                            .map(|s| s.len())
                            .sum::<usize>()
                })
                .sum();
            let attempts = graph.contributions;
            let internal = ADMISSIONS.get() - height - width - repeats as usize;
            assert_eq!(internal, attempts, "duplicate destination admission");
            assert_eq!(
                attempts,
                expected.len() * width,
                "repeated descriptor derivation"
            );
            assert_eq!(
                records,
                height + (1 + expected.len()) * width + usize::from(!distinct),
                "retained deliveries"
            );
            assert_eq!(
                KEY_PROBES.get(),
                if late {
                    width * (expected.len() + 1)
                } else {
                    0
                },
                "redundant key traversal"
            );
        }
    }
}
