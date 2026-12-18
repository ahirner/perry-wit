//! Descriptor facts move from a caller's origin to a callee that inspects it.
use super::*;
use crate::engine::types::InventoryId;

mod cache;
pub(super) use cache::PropertyReads;
mod transfer;
use cache::{AnswerPool, Answers};
type Properties = Pool<PropertySpan, Key>;
type SparseKeys = Option<Box<PropertySet>>;
type Projections = FxHashMap<(Provenance, Selector), (Provenance, Members)>;
pub(super) type ReadCache = Answers<Properties, Projections>;

impl subscriptions::Store for Pool<PropertySpan, Key> {
    fn discard(&mut self) {
        self.clear();
    }
}

impl AnswerPool for Pool<PropertySpan, Key> {
    type Span = PropertySpan;
    type Fields = SparseKeys;
    fn append(&mut self, keys: SparseKeys) -> PropertySpan {
        self.extend(keys.into_iter().flat_map(|keys| *keys))
    }
    fn slice(&self, span: PropertySpan) -> &[Key] {
        &self[span]
    }
}

pub(super) use transfer::Parts;
use transfer::{Catalog, Descriptors, Input, Key, Keys};

pub(super) type Inventories = transfer::Inventories<SparseKeys>;

#[cfg(test)]
thread_local! { static KEY_PROBES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

impl Keys for SparseKeys {
    type Hasher = FxBuildHasher;
    fn empty() -> Self {
        Self::default()
    }
    fn snapshot(source: perry_mir::scan::Position<&Self>) -> Self {
        source.index().clone()
    }
    fn offer(&mut self, key: perry_mir::scan::Position<Key>) -> bool {
        self.get_or_insert_default().insert(key.index())
    }
    fn entry(&self, index: perry_mir::scan::Position) -> Option<Key> {
        #[cfg(test)]
        KEY_PROBES.set(KEY_PROBES.get() + 1);
        self.as_ref()?.get_index(index.index()).copied()
    }
}

#[cfg(test)]
trait Records {
    fn records(&self) -> usize;
}
#[cfg(test)]
impl Records for Inventory {
    fn records(&self) -> usize {
        0
    }
}
#[cfg(test)]
impl Records for SparseKeys {
    fn records(&self) -> usize {
        self.as_ref().map_or(0, |keys| keys.len())
    }
}
#[cfg(test)]
impl<T> Records for Vec<T> {
    fn records(&self) -> usize {
        self.len()
    }
}
#[cfg(test)]
impl<T, H> Records for std::collections::HashSet<T, H> {
    fn records(&self) -> usize {
        self.len()
    }
}
#[cfg(test)]
impl<S: Records> Records for Descriptors<S> {
    fn records(&self) -> usize {
        self.local.records() + self.image.as_ref().map_or(0, |keys| keys.records())
    }
}

impl Facts {
    fn propagate(&mut self, source: InventoryId, input: Input) {
        self.origins.inventories.propagate(
            &mut self.subscriptions,
            &mut self.pending,
            source,
            input,
        );
    }

    pub(super) fn publish_property(&mut self, source: OriginId, part: Part, key: Property) {
        self.origins.inventories.publish_property(
            &mut self.subscriptions,
            &mut self.pending,
            source,
            (part, key),
        );
    }
}

pub(super) struct Inspection<'a> {
    pub(super) keys: &'a [Key],
    types: &'a TypeTable,
}

impl Inspection<'_> {
    pub(super) fn parts(&self, key: Property) -> Parts {
        transfer::parts(self.types, self.keys, key)
    }
}

impl transfer::Tables for Solver<'_, '_> {
    type Fields = SparseKeys;
    type List = facts::ReaderList;
    type Pool = Properties;
    type Values = Projections;
    type Bitmap = BitSet;
    type Address = Site;
    type Entry = Port;
    type Index = Slots;
    type Sets = OriginSets;
}

impl Catalog for Solver<'_, '_> {
    fn network(&mut self) -> transfer::Network<'_, Self> {
        let facts = &mut self.facts;
        (
            &mut facts.origins.inventories,
            &mut facts.subscriptions,
            &mut facts.pending,
        )
    }

    fn sets(&self) -> &OriginSets {
        &self.facts.origins.sets
    }

    fn ancestors(&mut self, reader: InstanceId, bases: Provenance) -> Provenance {
        self.lookup_chain(reader, bases)
    }

    fn source(&self, id: OriginId) -> (&Object, &Slots) {
        (&self.facts.origins.objects[id], &self.facts.origins.slots)
    }

    fn publish(&mut self, id: OriginId) {
        self.facts.publish(id);
    }

    fn inherited(&mut self, id: OriginId, keys: &mut Descriptors<SparseKeys>) {
        self.class_properties(id, |_, part, name, _| {
            if Inventory::Accessors.includes(part) {
                keys.insert((part, name));
            }
        });
    }
}

impl Solver<'_, '_> {
    pub(super) fn inspect_properties(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        kind: Inventory,
    ) -> Inspection<'_> {
        let span = transfer::inspect(self, reader, (bases, kind));
        Inspection {
            keys: self.facts.subscriptions.cache.properties.slice(span),
            types: self.types,
        }
    }

    pub(super) fn connect_demands(&mut self, edge: EdgeId, target: OriginId, bases: Provenance) {
        let Some(&demands) = self.facts.origins.inventories.index.get(target) else {
            return;
        };
        for id in demands.into_iter().flatten() {
            self.forward_properties(edge, bases, id);
        }
    }

    fn forward_properties(&mut self, edge: EdgeId, bases: Provenance, target: InventoryId) {
        let reader = self.facts.origins.edges[edge].caller;
        let kind = self.facts.origins.inventories.rows[target].kind;
        let (sources, unknown) = self.inventory_sources(reader, (bases, kind));
        if let Some(key) = unknown {
            self.facts.propagate(target, Input::Descriptor(key));
        }
        transfer::connect(self, (edge, target), sources);
    }
}

#[test]
fn descriptor_work_tracks_the_image_and_retains_no_delivery_history() {
    let mut replayed = false;
    let mut retained = false;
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
                .register((source, kind), Descriptors::new());
            KEY_PROBES.set(0);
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
                            .register((target, kind), Descriptors::new());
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
                    .exported()
                    .as_ref()
                    .unwrap()
                    .iter()
                    .eq(expected.iter())
            );
            assert_eq!(source_row.consumers.len(), width);
            assert!(graph.pending.is_empty());
            assert!(graph.buffer.is_empty());
            for &target in &source_row.consumers {
                let row = &graph.rows[target];
                assert!(row.keys.local.as_ref().unwrap().iter().eq(expected.iter()));
            }
            let records = graph.rows.iter().map(transfer::Row::records).sum::<usize>();
            let attempts = facts.origins.inventories.contributions;
            let probes = KEY_PROBES.get();
            println!(
                "height={height} width={width} late={late} image={} repeats={repeats} attempts={attempts} records={records} probes={probes}",
                expected.len()
            );
            replayed |= attempts != expected.len() * width;
            retained |= records != height + (1 + expected.len()) * width + usize::from(!distinct);
        }
    }
    assert!(!replayed, "repeated descriptor derivation");
    assert!(!retained, "retained deliveries");
}
