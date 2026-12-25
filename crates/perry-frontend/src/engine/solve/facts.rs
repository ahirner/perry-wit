use super::origins::{Property, ShapeReads};
use super::property::Changes;
pub(super) use super::subscriptions::Subscriptions;
use super::*;
use crate::engine::types::Access;
use std::ops::Index;

#[derive(Default)]
pub(super) struct Facts {
    pub(super) values: Locations,
    pub(super) origins: Origins,
    pub(super) subscriptions: Subscriptions,
    pub(super) pending: Worklist,
    pub(super) escaping: BitSet,
    pub(super) dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) dynamic_epoch: u32,
    pub(super) identified: BitSet,
    pub(super) assigned: BitSet,
    pub(super) flags: ProgramFlags,
    pub(super) changes: Changes,
    pub(super) reads_constructor: bool,
}

pub(super) struct ResolvedFacts {
    pub(super) locations: IdxVec<LocId, Ty>,
    pub(super) escaping_env_templates: BitSet,
    pub(super) flags: ProgramFlags,
}

/// Facts shared by all reachable functions and their module initializer.
#[derive(Debug, Default)]
pub(crate) struct ProgramFlags {
    /// Inline scalar bitmask (following `cranelift-bitset`'s `ScalarBitSet` pattern) for the
    /// fixed `DynamicSource` flags without heap allocation.
    sources: u64,
    pub(crate) homes: Homes,
    pub(crate) reads_function_name: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) throws_symbol: bool,
    pub(crate) uses_global_this: bool,
    pub(crate) reads_prototype: bool,
    pub(crate) reads_to_string_tag: bool,
    pub(super) mutates_dynamic: bool,
    pub(super) shows_descriptors: bool,
    pub(super) coerces_indexed_property: bool,
    pub(super) assigns_object_to_dynamic: bool,
    pub(super) tests_integrity: bool,
}

impl ProgramFlags {
    pub(super) fn observes(&self, source: DynamicSource) -> bool {
        (self.sources & (1u64 << source.index())) != 0
    }
    pub(crate) fn sparse_arrays(&self) -> bool {
        self.observes(DynamicSource::SparseArrays)
    }
    pub(crate) fn error_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[Home::ErrorPrototype]))
    }
    pub(crate) fn bigint_array_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[
            Home::BigInt64ArrayPrototype,
            Home::BigUint64ArrayPrototype,
        ]))
    }
    pub(in crate::engine) fn observes_integrity(&self) -> bool {
        self.mutates_dynamic || self.shows_descriptors || self.tests_integrity
    }
}

impl Facts {
    pub(super) fn new() -> Self {
        Self {
            // Every object reaches `Object.prototype`, and the runtime makes arrays and strings
            // from dynamic values, as `JSON.parse` and string concatenation do.
            flags: ProgramFlags {
                homes: Homes::of(&[
                    Home::ObjectPrototype,
                    Home::ArrayPrototype,
                    Home::StringPrototype,
                ]),
                ..ProgramFlags::default()
            },
            ..Self::default()
        }
    }

    pub(super) fn has_source(&mut self, reader: InstanceId, source: DynamicSource) -> bool {
        self.subscriptions.read(reader, Fact::Source(source));
        self.flags.observes(source)
    }

    /// Record that dynamic code can hold objects with these prototypes.
    pub(super) fn reach(&mut self, homes: Homes) {
        let added = homes.without(self.flags.homes);
        self.flags.homes.insert(homes);
        for home in added.iter() {
            self.mark(Fact::ReachedPrototype(home as u8));
        }
    }

    pub(super) fn reaches(&mut self, reader: InstanceId, homes: Homes) -> bool {
        let reached = self.flags.homes.intersects(homes);
        if !reached {
            for home in homes.iter() {
                self.subscriptions
                    .read(reader, Fact::ReachedPrototype(home as u8));
            }
        }
        reached
    }

    pub(super) fn modified(&mut self, kind: Change, key: Property) {
        self.changes
            .record(kind, key, &mut self.subscriptions, &mut self.pending);
    }

    pub(super) fn modified_at(
        &mut self,
        types: &TypeTable,
        reader: InstanceId,
        kind: Change,
        key: Property,
    ) -> bool {
        self.changes
            .observes(types, kind, key, &mut self.subscriptions, reader)
    }

    pub(super) fn add_source(&mut self, source: DynamicSource) {
        use DynamicSource::*;
        let mask = 1u64 << source.index();
        if (self.flags.sources & mask) != 0 {
            return;
        }
        self.flags.sources |= mask;
        // A dynamic write can leave a hole only if a compiled array also escaped.
        if matches!(source, DynamicArray | DynamicElementWrite) {
            if self.flags.observes(DynamicArray) && self.flags.observes(DynamicElementWrite) {
                self.add_source(SparseArrays);
            }
        } else {
            self.mark(Fact::Source(source));
        }
    }

    pub(super) fn mark(&mut self, fact: Fact) {
        self.bump_origin_rev(fact);
        self.subscriptions.announce(&mut self.pending, fact, None);
    }

    pub(super) fn mark_dynamic(&mut self, template: Option<TemplateId>) {
        if let Some(template) = template
            && self.dynamic.insert(template.index())
        {
            self.dynamic_epoch = self.dynamic_epoch.wrapping_add(1);
            self.mark(Fact::Flag(Flag::Dynamic(template)));
        }
    }

    pub(super) fn escape_constructor(&mut self, index: &ModuleIndex<'_>, id: ClassId) {
        for ancestor in index.ancestry(id) {
            if self.escaped_constructors.insert(ancestor.0 as usize) {
                self.dynamic_epoch = self.dynamic_epoch.wrapping_add(1);
                self.mark(Fact::Flag(Flag::EscapedConstructor(ancestor)));
            }
            self.mark_dynamic(index.class(ancestor).identity_template());
        }
    }
    pub(super) fn len(&self) -> usize {
        self.values.len()
    }

    pub(super) fn alloc(&mut self, initial: Ty) -> LocId {
        self.values.push(initial)
    }

    pub(super) fn alloc_locations(
        &mut self,
        values: impl ExactSizeIterator<Item = Ty>,
    ) -> LocationSpan {
        self.values.append(values)
    }

    pub(super) fn read_storage(&mut self, reader: impl Into<Option<InstanceId>>, loc: LocId) {
        if let Some(reader) = reader.into() {
            self.subscriptions.read(reader, Fact::Storage(loc));
        }
    }

    pub(super) fn sync(&mut self, accesses: &[Access]) {
        let reader = self.subscriptions.active_site.map(|(owner, _)| owner);
        for &access in accesses {
            match (access, reader) {
                (Access::Read(ty), Some(reader)) => {
                    self.subscriptions.read(reader, Fact::Object(ty));
                }
                (Access::Read(_), None) => {}
                (Access::Changed(ty), _) => self.mark(Fact::Object(ty)),
            }
        }
    }

    pub(super) fn query(&mut self, reader: InstanceId, flag: Flag) -> bool {
        self.subscriptions.read(reader, Fact::Flag(flag));
        match flag {
            Flag::Escape(id) => self.escaping.contains(id.index()),
            Flag::Dynamic(id) => self.dynamic.contains(id.index()),
            Flag::Identity(id) => self.identified.contains(id.index()),
            Flag::Assigned(name) => self.assigned.contains(name.index()),
            Flag::EscapedConstructor(id) => self.escaped_constructors.contains(id.0 as usize),
        }
    }

    pub(super) fn finish(self, types: &TypeTable) -> ResolvedFacts {
        ResolvedFacts {
            locations: self.values.types(types),
            escaping_env_templates: self.escaping,
            flags: self.flags,
        }
    }
}

impl Index<LocId> for Facts {
    type Output = Ty;

    fn index(&self, loc: LocId) -> &Ty {
        &self.values[loc].ty
    }
}

impl Subscriptions {
    pub(super) fn check_reader(&self, reader: InstanceId) {
        assert!(matches!(self.active_site,Some((owner,_)) if owner==reader));
    }

    pub(super) fn read_cache(
        &mut self,
        reader: InstanceId,
    ) -> &mut rustc_hash::FxHashMap<Provenance, ShapeReads> {
        self.check_reader(reader);
        &mut self.cache
    }

    pub(super) fn delivery(&self, fact: Fact) -> Delivery {
        let (kind, id) = fact.key();
        match self.rows[kind].get(id) {
            Some(row) => row.delivery,
            None => Delivery::Never,
        }
    }

    #[inline]
    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        self.subscribe(reader, fact, false)
    }

    #[inline]
    pub(super) fn project(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        self.subscribe(reader, fact, true)
    }

    pub(super) fn observed(&self, fact: Fact) -> bool {
        let (kind, id) = fact.key();
        match self.rows[kind].get(id) {
            Some(row) => !row.readers.is_empty(),
            None => false,
        }
    }

    pub(super) fn retain(&mut self, mut live: impl FnMut(Reader) -> bool) {
        for row in self.rows.iter_mut().flatten() {
            row.readers.retain(|reader| live(*reader));
        }
    }

    pub(super) fn count(&self) -> usize {
        self.rows.iter().flatten().map(|r| r.readers.len()).sum()
    }
}
