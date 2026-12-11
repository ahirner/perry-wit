use super::*;
use crate::engine::types::{NameId, PropertiesId};
use perry_mir::ValueKind;
use std::ops::Index;

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    DateValue,
    IteratorProtocol,
    IteratorWrite(ValueKind),
}

impl DynamicSource {
    fn index(self) -> usize {
        match self {
            Self::CallableProperty => 0,
            Self::DateValue => 1,
            Self::IteratorProtocol => 2,
            Self::IteratorWrite(kind) => 3 + kind as usize,
        }
    }

    pub(super) fn iterator_writes(kind: ValueKind) -> [Self; 2] {
        [
            Self::IteratorWrite(kind),
            Self::IteratorWrite(ValueKind::Json),
        ]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Fact {
    Escape(TemplateId),
    Storage(LocId),
    /// The template's function values are dynamic objects from their creation.
    Dynamic(TemplateId),
    /// The class constructor itself escaped as a dynamic value.
    EscapedConstructor(ClassId),
    /// The closure template's values are compared with each other, so each evaluation allocates
    /// an environment that identifies it, even without captures.
    Identity(TemplateId),
    /// A function may have an own `.call` or `.apply` property, which replaces the frozen built-in.
    MutatesCallOrApply,
    DynamicSource(DynamicSource),
    /// An array element may have been deleted or written sparsely.
    SparseWrites,
    /// A boxed callable dispatcher (`BoxedDispatcher`) has been requested.
    HasBoxedCall,
    Exception(Ty),
    /// A `"then"` property or prototype may have been added dynamically to a guest object.
    MutatesThen,
    /// A nullish-initialized field of this closed record was assigned a non-nullish value.
    WidenedRecord(PropertiesId),
}

/// The number of [Fact] kinds.
const KINDS: usize = 12;

impl Fact {
    fn key(self) -> (usize, usize) {
        match self {
            Self::Escape(id) => (0, id.index()),
            Self::Storage(id) => (1, id.index()),
            Self::Dynamic(id) => (2, id.index()),
            Self::EscapedConstructor(id) => (3, id.0 as usize),
            Self::Identity(id) => (4, id.index()),
            Self::MutatesCallOrApply => (5, 0),
            Self::DynamicSource(source) => (6, source.index()),
            Self::SparseWrites => (7, 0),
            Self::HasBoxedCall => (8, 0),
            Self::MutatesThen => (9, 0),
            Self::Exception(ty) => (10, ty.index()),
            Self::WidenedRecord(id) => (11, id.index()),
        }
    }
}

#[derive(Default)]
pub(super) struct Facts {
    values: IdxVec<LocId, Ty>,
    parents: IdxVec<LocId, LocId>,
    pub(super) dirty: [BitSet; KINDS],
    pub(super) escaping: BitSet,
    pub(super) boxed_locals: BitSet,
    pub(super) dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) identified: BitSet,
    declared: BitSet,
    pub(super) self_nested: BitSet,
    /// Roots of the cells and class fields that a dynamic value reaches: a value written into
    /// one later becomes dynamic too.
    pub(super) escaped: BitSet,
    /// The objects holding built-in functions that dynamic values reach.
    pub(super) homes: Homes,
    /// Whether a compiled array reaches dynamic code, whose writes can leave holes in it.
    pub(super) dynamic_arrays: bool,
    /// Whether any reachable read can observe `Function.prototype.name`.
    pub(super) reads_function_name: bool,
    pub(super) throws_symbol: bool,
    /// Whether any reachable read can observe `Function.prototype.length`.
    pub(super) reads_function_length: bool,
    /// Whether any reachable dynamic read can observe `.constructor` on an instance.
    pub(super) reads_constructor: bool,
    /// Whether any reachable expression mutates or deletes a property on a dynamic object.
    pub(super) mutates_dynamic: bool,
    /// Whether any reachable expression observes `globalThis`.
    pub(super) uses_global_this: bool,
    /// Whether any reachable expression observes `Symbol.toStringTag`.
    pub(super) reads_to_string_tag: bool,
    /// Whether any reachable expression can hold a built-in prototype: it reads a `prototype`
    /// or `__proto__` property, or asks for an object's prototype.
    pub(super) reads_prototype: bool,
    /// Whether any reachable expression takes a descriptor of a dynamic object.
    pub(super) shows_descriptors: bool,
    /// Whether any reachable expression tests the integrity of a dynamic object.
    pub(super) tests_integrity: bool,
    /// Whether any reachable expression may mutate a `.call` or `.apply` property on a function.
    pub(super) mutates_call_or_apply: bool,
    dynamic_sources: BitSet,
    /// Whether a boxed callable dispatcher has been requested.
    pub(super) has_boxed_call: bool,
    /// Whether a `"then"` property or prototype may have been written dynamically.
    pub(super) mutates_then: bool,
    /// Fields initialized with `undefined` or `null` that received a non-nullish write.
    pub(super) widened_fields: HashMap<PropertiesId, Vec<NameId>>,
}

pub(super) struct ResolvedFacts {
    pub(super) locations: IdxVec<LocId, Ty>,
    pub(super) self_nested_locs: BitSet,
    pub(super) escaping_env_templates: BitSet,
    pub(super) boxed_locals: BitSet,
    pub(super) flags: ProgramFlags,
}

/// What reachable code observes of built-in objects and function metadata, program-wide.
#[derive(Debug)]
pub(crate) struct ProgramFlags {
    dynamic_sources: BitSet,
    pub(crate) homes: Homes,
    pub(crate) reads_function_name: bool,
    /// An unknown thrown value or rejection can carry a symbol where its source boxes one.
    pub(crate) throws_symbol: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) uses_global_this: bool,
    /// Whether code can hold a built-in prototype ([Facts::reads_prototype]).
    pub(crate) reads_prototype: bool,
    /// Whether code mutates, describes or tests the integrity of a dynamic object, which tells a
    /// frozen object from an unfrozen one.
    pub(crate) observes_integrity: bool,
    /// Whether an error can become a dynamic value ([perry_mir::mark_error_views]), whose own
    /// properties dynamic code can change and whose name its prototype holds.
    pub(crate) error_views: bool,
    pub(crate) reads_to_string_tag: bool,
}

impl ProgramFlags {
    pub(crate) fn iterator_overridden(&self, kind: ValueKind) -> bool {
        DynamicSource::iterator_writes(kind)
            .into_iter()
            .any(|write| self.dynamic_sources.contains(write.index()))
    }
}

impl Facts {
    pub(super) fn new(values: IdxVec<LocId, Ty>) -> Self {
        let mut parents = IdxVec::default();
        for id in values.ids() {
            parents.push(id);
        }
        Self {
            values,
            parents,
            // Every object reaches `Object.prototype`, and the runtime makes arrays and strings
            // from dynamic values, as `JSON.parse` and string concatenation do.
            homes: Homes::of(&[
                Home::ObjectPrototype,
                Home::ArrayPrototype,
                Home::StringPrototype,
            ]),
            ..Self::default()
        }
    }

    pub(super) fn observe_dynamic_source(&mut self, source: DynamicSource) {
        if self.dynamic_sources.insert(source.index()) {
            self.mark(Fact::DynamicSource(source));
        }
    }

    pub(super) fn widen_field(&mut self, props: PropertiesId, name: NameId) {
        let fields = self.widened_fields.entry(props).or_default();
        if !fields.contains(&name) {
            fields.push(name);
            self.mark(Fact::WidenedRecord(props));
        }
    }

    pub(super) fn mark(&mut self, fact: Fact) {
        let (kind, id) = fact.key();
        self.dirty[kind].insert(id);
    }

    /// Marks `id` and every superclass in its heritage chain as an escaped constructor whose
    /// statics and prototype methods may be observed or mutated dynamically.
    pub(super) fn escape_constructor(&mut self, index: &ModuleIndex<'_>, id: ClassId) {
        for ancestor in index.ancestry(id) {
            if self.escaped_constructors.insert(ancestor.0 as usize) {
                self.mark(Fact::EscapedConstructor(ancestor));
            }
            if let Some(template) = index.class(ancestor).identity_template()
                && self.dynamic.insert(template.index())
            {
                self.mark(Fact::Dynamic(template));
            }
        }
    }
    pub(super) fn len(&self) -> usize {
        self.values.len()
    }

    pub(super) fn alloc(&mut self, initial: Ty) -> LocId {
        let id = self.values.push(initial);
        self.parents.push(id);
        id
    }

    pub(super) fn activation(&mut self, values: Vec<Ty>) -> ActivationSpan {
        let span = self.values.append_activation(values);
        for id in span.locations() {
            self.parents.push(id);
        }
        span
    }

    pub(super) fn root(&mut self, mut loc: LocId) -> LocId {
        while self.parents[loc] != loc {
            let next = self.parents[self.parents[loc]];
            self.parents[loc] = next;
            loc = next;
        }
        loc
    }

    pub(super) fn resolve(&self, mut loc: LocId) -> (LocId, Ty) {
        while self.parents[loc] != loc {
            loc = self.parents[loc];
        }
        (loc, self.values[loc])
    }

    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) {
        let root = self.root(loc);
        if self.join(types, root, value) {
            self.mark(Fact::Storage(root));
        }
    }

    pub(super) fn join(&mut self, types: &mut TypeTable, root: LocId, value: Ty) -> bool {
        if self.declared.contains(root.index()) {
            return false;
        }
        let old = self.values[root];
        let (next, nested) = types.join_bounded(old, value);
        if nested {
            self.self_nested.insert(root.index());
        }
        self.values[root] = next;
        old != next
    }

    pub(super) fn declare(&mut self, loc: LocId, value: Ty) {
        let root = self.root(loc);
        self.set(root, value);
        self.declared.insert(root.index());
    }

    pub(super) fn set(&mut self, loc: LocId, value: Ty) {
        if self.values[loc] != value {
            self.values[loc] = value;
            self.mark(Fact::Storage(loc));
        }
    }

    pub(super) fn share_elements(&mut self, types: &mut TypeTable, left: LocId, right: LocId) {
        let left = self.root(left);
        let right = self.root(right);
        if left == right {
            return;
        }
        let root = left.min(right);
        let alias = left.max(right);
        self.write(types, root, self.values[alias]);
        self.parents[alias] = root;
        // Readers of the retired location must resubscribe even when its type matched.
        self.mark(Fact::Storage(alias));
        if self.self_nested.contains(alias.index()) {
            self.self_nested.insert(root.index());
        }
        if self.escaped.contains(alias.index()) {
            self.escaped.insert(root.index());
        }
    }

    pub(super) fn finish(mut self) -> ResolvedFacts {
        for alias in self.parents.ids() {
            let root = self.root(alias);
            self.values[alias] = self.values[root];
            if self.self_nested.contains(root.index()) {
                self.self_nested.insert(alias.index());
            }
        }
        ResolvedFacts {
            locations: self.values,
            self_nested_locs: self.self_nested,
            escaping_env_templates: self.escaping,
            boxed_locals: self.boxed_locals,
            flags: ProgramFlags {
                dynamic_sources: self.dynamic_sources,
                homes: self.homes,
                reads_function_name: self.reads_function_name,
                throws_symbol: self.throws_symbol,
                reads_function_length: self.reads_function_length,
                uses_global_this: self.uses_global_this,
                reads_prototype: self.reads_prototype,
                observes_integrity: self.mutates_dynamic
                    || self.shows_descriptors
                    || self.tests_integrity,
                error_views: self.homes.intersects(Homes::of(&[Home::ErrorPrototype])),
                reads_to_string_tag: self.reads_to_string_tag,
            },
        }
    }
}

impl Index<LocId> for Facts {
    type Output = Ty;

    fn index(&self, loc: LocId) -> &Ty {
        &self.values[self.resolve(loc).0]
    }
}

#[derive(Default)]
pub(super) struct Subscriptions {
    pub(super) inputs: IdxVec<InstanceId, Vec<Fact>>,
    readers: [Vec<Vec<InstanceId>>; KINDS],
}

impl Subscriptions {
    pub(super) fn read_source(
        &mut self,
        reader: InstanceId,
        source: DynamicSource,
        facts: &Facts,
    ) -> bool {
        self.read(reader, Fact::DynamicSource(source));
        facts.dynamic_sources.contains(source.index())
    }

    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) {
        let (kind, id) = fact.key();
        let column = &mut self.readers[kind];
        if column.len() <= id {
            column.resize_with(id + 1, Vec::new);
        }
        let readers = &mut column[id];
        if let Err(index) = readers.binary_search(&reader) {
            readers.insert(index, reader);
            self.inputs[reader].push(fact);
        }
    }

    pub(super) fn forget(&mut self, reader: InstanceId) {
        for fact in self.inputs[reader].drain(..) {
            let (kind, id) = fact.key();
            if let Some(readers) = self.readers[kind].get_mut(id)
                && let Ok(index) = readers.binary_search(&reader)
            {
                readers.remove(index);
            }
        }
    }

    pub(super) fn affected<'a>(
        &'a self,
        dirty: &'a [BitSet; KINDS],
    ) -> impl Iterator<Item = InstanceId> + 'a {
        dirty
            .iter()
            .zip(&self.readers)
            .flat_map(|(dirty, readers)| {
                dirty
                    .iter()
                    .filter_map(|id| readers.get(id))
                    .flatten()
                    .copied()
            })
    }
}
