use super::property::{Edit, Edits, Probe, Reach};
pub(super) use super::subscriptions::Subscriptions;
use super::subscriptions::Worklist;
use super::*;
use crate::engine::types::{Access, NameId};
use std::ops::Index;

#[derive(Default)]
pub(super) struct Facts {
    pub(super) values: IdxVec<LocId, Ty>,
    subscriptions: Subscriptions,
    pending: Worklist,
    pub(super) escaping: BitSet,
    dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) dynamic_epoch: u32,
    identified: BitSet,
    assigned: BitSet,
    pub(super) flags: ProgramFlags,
    published: Edits,
}

pub(super) struct ResolvedFacts {
    pub(super) locations: IdxVec<LocId, Ty>,
    pub(super) escaping_env_templates: BitSet,
    pub(super) flags: ProgramFlags,
}

/// Facts shared by all reachable functions and their module initializer.
#[derive(Debug, Default)]
pub(crate) struct ProgramFlags {
    sources: u32,
    pub(crate) homes: Homes,
}

impl ProgramFlags {
    pub(crate) fn observes(&self, source: Observation) -> bool {
        (self.sources & (1u32 << source.index())) != 0
    }
    pub(crate) fn sparse_arrays(&self) -> bool {
        self.observes(Observation::SparseArrays)
    }
    pub(crate) fn installs_to_string_tags(&self) -> bool {
        self.observes(Observation::ToStringTag)
            || (self.observes(Observation::ReceiverLabel)
                && self.homes.intersects(Homes::of(Home::NAMESPACES)))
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
        [
            Observation::DynamicWrite,
            Observation::Descriptors,
            Observation::Integrity,
        ]
        .into_iter()
        .any(|op| self.observes(op))
    }
}

impl Facts {
    pub(super) fn for_program(index: &ModuleIndex<'_>, sparse_arrays: bool) -> Self {
        let mut facts = Facts::new();
        if index.locations.is_empty() {
            facts.alloc(Ty::VOID);
        } else {
            facts.values = index.locations.filled(Ty::BOTTOM);
        }
        if sparse_arrays {
            facts.observe(Observation::SparseArrays);
        }
        for class in index.classes.values().filter(|c| {
            c.hierarchy
                || c.declaration
                    .fields
                    .iter()
                    .any(|field| field.key_expr.is_some())
        }) {
            if let Some(template) = class.identity_template() {
                facts.dynamic.insert(template.index());
            }
            // The class reaches the homes of the built-in class it names. A parent that an
            // expression gives is a value the solver evaluates, which reaches its homes there.
            if let Some(name) = class.declaration.extends_name.as_deref() {
                facts.flags.homes.insert(Homes::binding(name));
            }
        }
        facts
    }

    pub(super) fn is_dynamic(&self, template: TemplateId) -> bool {
        self.dynamic.contains(template.index())
    }

    pub(super) fn listen(&mut self, reader: InstanceId, fact: Fact) {
        self.subscriptions.read(reader, fact);
    }

    pub(super) fn forget_retired(&mut self, live: &BitSet) {
        self.subscriptions
            .retain(|reader| live.contains(reader.index()));
    }

    pub(super) fn site(&self, caller: InstanceId) -> Option<crate::engine::types::ExprIdx> {
        match self.subscriptions.current() {
            Some((owner, site)) if owner == caller => site,
            _ => None,
        }
    }

    pub(super) fn acknowledge(&mut self, reader: InstanceId) {
        self.pending.shift_remove(&reader);
    }

    pub(super) fn has_readers(&self) -> bool {
        !self.pending.is_empty()
    }
    pub(super) fn replay(&mut self) -> Option<Worklist> {
        self.has_readers()
            .then(|| std::mem::take(&mut self.pending))
    }
    pub(super) fn record_collapse(&mut self) {
        self.subscriptions.set_dirty(true);
    }
    pub(super) fn begin_check(&mut self) -> usize {
        self.subscriptions.set_dirty(false);
        self.subscriptions.count()
    }
    pub(super) fn check(&mut self, observed: usize) -> Result<()> {
        if self.subscriptions.count() != observed {
            return Err(Diagnostic::internal(
                "fixed-point check discovered a dependency",
            ));
        }
        if self.subscriptions.set_dirty(false) || self.has_readers() {
            return Err(Diagnostic::internal(
                "fixed-point check changed a solver fact",
            ));
        }
        Ok(())
    }
    fn new() -> Self {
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

    pub(super) fn observed(&mut self, reader: InstanceId, source: Observation) -> bool {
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

    pub(super) fn publish(&mut self, reach: Reach, edit: Edit) {
        (self.published).record(reach, edit, &mut self.subscriptions, &mut self.pending);
    }

    pub(super) fn published(
        &mut self,
        types: &TypeTable,
        reader: InstanceId,
        reach: Reach,
        probe: Probe,
    ) -> bool {
        (self.published).answer(types, reach, probe, &mut self.subscriptions, reader)
    }

    pub(super) fn all_published(
        &mut self,
        reader: InstanceId,
        test: impl Fn(Edit) -> bool,
    ) -> bool {
        self.published.all(&mut self.subscriptions, reader, test)
    }

    pub(super) fn observe(&mut self, source: Observation) {
        let mask = 1u32 << source.index();
        if (self.flags.sources & mask) != 0 {
            return;
        }
        self.flags.sources |= mask;
        self.mark(Fact::Source(source));
    }

    pub(super) fn mark(&mut self, fact: Fact) {
        self.subscriptions.announce(&mut self.pending, fact);
    }

    pub(super) fn mark_dynamic(&mut self, template: Option<TemplateId>) {
        if let Some(template) = template
            && self.dynamic.insert(template.index())
        {
            self.dynamic_epoch = self.dynamic_epoch.wrapping_add(1);
            self.mark(Fact::Flag(Flag::Dynamic(template)));
        }
    }

    /// Give each evaluation of the closure `template` an environment that identifies it.
    pub(super) fn identify(&mut self, template: TemplateId) {
        if self.identified.insert(template.index()) {
            self.mark(Fact::Flag(Flag::Identity(template)));
        }
    }

    pub(super) fn assign(&mut self, name: NameId) {
        if self.assigned.insert(name.index()) {
            self.mark(Fact::Flag(Flag::Assigned(name)));
        }
    }

    pub(super) fn escape(&mut self, index: &ModuleIndex<'_>, identity: FuncIdentity) {
        let template = identity.template;
        if identity.zero_sized(&index.capture_free_templates)
            || !self.escaping.insert(template.index())
        {
            return;
        }
        self.mark(Fact::Flag(Flag::Escape(template)));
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

    pub(super) fn read_storage(&mut self, reader: impl Into<Option<InstanceId>>, loc: LocId) {
        if let Some(reader) = reader.into() {
            self.subscriptions.read(reader, Fact::Storage(loc));
        }
    }

    pub(super) fn sync(&mut self, accesses: &[Access]) {
        let reader = self.subscriptions.current().map(|(owner, _)| owner);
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
            locations: self.values.map(|&ty| types.canonical(ty)),
            escaping_env_templates: self.escaping,
            flags: self.flags,
        }
    }
}

impl Index<LocId> for Facts {
    type Output = Ty;

    fn index(&self, loc: LocId) -> &Ty {
        &self.values[loc]
    }
}

impl Solver<'_, '_> {
    /// Nested expressions may use different owners and must restore the enclosing site on error.
    pub(super) fn reading<T>(
        &mut self,
        reader: InstanceId,
        site: Option<crate::engine::types::ExprIdx>,
        evaluate: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let previous = self.facts.subscriptions.enter(reader, site);
        let result = evaluate(self);
        self.facts.subscriptions.resume(previous);
        result
    }
}
