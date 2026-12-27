//! Exposed storage is indexed in the scope that can name it. Calls substitute
//! those names before a retained operation can reach the caller's objects.
use super::*;
use crate::engine::{solve::property::Needs, types::PropertiesId};

impl Solver<'_, '_> {
    #[inline]
    pub(in crate::engine::solve) fn expose(&mut self, bases: Provenance) {
        let mut pending = Vec::new();
        let mut next = Some(bases.members());
        while let Some(members) = next {
            match members {
                Members::Empty => {}
                Members::One(id) => self.expose_object(id, &mut pending),
                Members::Set(id) => {
                    let origins = &mut self.facts.origins;
                    if origins.exposed_sets.insert(id.index()) {
                        match origins.sets.node(id) {
                            OriginNode::Words((start, end)) => {
                                for mut word in origins.sets.pool()[start..end].iter().copied() {
                                    pending.extend(
                                        std::iter::from_fn(|| word.pop()).map(Members::One),
                                    );
                                }
                            }
                            OriginNode::Fork(_, sets) => pending.extend(sets.map(Members::Set)),
                        }
                    }
                }
            }
            next = pending.pop();
        }
    }

    fn expose_object(&mut self, id: OriginId, pending: &mut Vec<Members>) {
        if self.facts.origins.objects[id].visibility.exposed() {
            return;
        }
        self.facts.publish(id);
        self.facts.origins.objects[id].visibility = Visibility::Exposed;
        self.facts.mark(Fact::Origin(id));
        if let Some(object) = self.allocated_object(id) {
            self.types.unlist(object);
        }
        if let Some(array) = self.allocation_layout(id) {
            self.facts.add_source(DynamicSource::DynamicArray);
            self.make_dynamic(array);
        }
        if self.index.has_class_inheritance
            && let Origin::Input(owner, Port::Class(class, home)) =
                self.facts.origins.objects[id].name
            && let Some(parent) = self.index.class(class).parent
        {
            pending.push(self.facts.input(owner, Port::Class(parent, home)).members());
        }
        let mut rows = Cursor::All(self.facts.origins.objects[id].slots);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            let value = self.facts.values[slot];
            let members = value.origin.members();
            if members != Members::Empty {
                pending.push(members);
            }
            self.observe_exposed_slot(key, value.ty);
        }
    }

    fn observe_exposed_slot(&mut self, key: Selector, ty: Ty) {
        // A retained closure can reach a capture, but JS cannot read its
        // lexical slot as a property. Boxing it can erase a promise resolver.
        if !matches!(key, Selector::Capture(_)) {
            self.make_dynamic(ty);
        }
    }

    pub(super) fn affects_array(&self, key: Property) -> bool {
        key.overlaps(Property::Element, self.types)
            || matches!(key, Property::Field(name) if self.types.name_str(name) == "length")
    }

    fn reaches(&self, key: Property, slots: PropertiesId) -> bool {
        (self.types.object_slice(slots).iter())
            .any(|slot| key.overlaps(Property::Field(slot.name), self.types))
    }

    pub(in crate::engine::solve) fn reconfigure_shared(&mut self) {
        for base in self.facts.origins.objects.ids() {
            let record =
                (self.allocation_record(base)).and_then(|object| self.types.carrier(object));
            let Some(slots) = record else {
                continue;
            };
            let mut rows = Cursor::All(self.facts.origins.objects[base].slots);
            while let Some((key, _)) = rows.entry(&self.facts.origins.slots) {
                if key
                    .reconfigured()
                    .is_some_and(|key| self.reaches(key, slots))
                {
                    self.facts.require_properties(base);
                    break;
                }
            }
        }
    }

    fn reconfigure(&mut self, base: OriginId, key: Property) {
        match self.facts.origins.objects[base].name {
            Origin::Alloc(Site {
                operation: Operation::External(_),
                ..
            }) if self.affects_array(key) => self.facts.require_properties(base),
            Origin::Alloc(_) => {
                let object = self.allocated_object(base);
                let affects = match object.and_then(|object| self.types.layout(object)) {
                    Some(Layout::Tuple(_) | Layout::Array(_)) => self.affects_array(key),
                    Some(Layout::Record(slots)) => {
                        object.inspect(|&object| self.types.unlist(object));
                        self.reaches(key, slots)
                    }
                    _ => false,
                };
                if affects {
                    self.facts.require_properties(base);
                }
            }
            name => {
                let array = self.affects_array(key);
                if array {
                    self.facts.require_properties(base);
                }
                if let Origin::Input(owner, _) = name
                    && self.body(owner).is_detached()
                {
                    self.facts.modified(Change::Descriptor, key);
                    if array {
                        self.facts.add_source(DynamicSource::ReconfiguredArray);
                    }
                }
            }
        }
    }

    pub(in crate::engine::solve) fn mutate(
        &mut self,
        owner: InstanceId,
        base: Value,
        key: Selector,
        value: Value,
    ) {
        let boxed = self.is_boxed(base.ty);
        for ty in self.types.alternatives(base.ty).to_vec() {
            match self.types.receivers(ty) {
                Some(named) => {
                    let needs = if named == ty && !boxed {
                        key.needs(self.types)
                    } else {
                        key.dynamic_needs(self.types)
                    };
                    self.reshape(named, needs);
                }
                None => {
                    let needs = key.dynamic_needs(self.types);
                    if needs != Needs::default() {
                        self.require_storage(base.origin, needs);
                    }
                }
            }
        }
        self.publish_write(owner, base, key, value);
    }

    /// Gives every object that the bases can be the storage that a write to it needs.
    pub(super) fn require_storage(&mut self, bases: Provenance, needs: Needs) {
        if bases.is_open() {
            self.reshape_dynamic(needs);
        }
        self.for_origins(bases, |solver, base| {
            let name = solver.facts.origins.objects[base].name;
            if matches!(name, Origin::Alloc(_)) {
                if let Some(object) = solver.allocated_object(base) {
                    solver.reshape(object, needs);
                } else if solver.created_data(base).is_none() {
                    solver.reshape_dynamic(needs);
                }
                return;
            }
            let slot = solver
                .facts
                .slot(Target::Named(base), Selector::Reshaped(needs));
            solver.record_timing(Fact::Storage(slot));
            solver
                .facts
                .write_slot(solver.types, slot, Value::scalar(Ty::VOID));
            let body = solver.facts.origins.owner(name);
            if solver.body(body).is_detached() {
                solver.reshape_dynamic(needs);
            }
        });
    }

    /// The effect carries the element after conversion to a fixed array view.
    /// The assignment expression itself still returns its original operand.
    pub(super) fn publish_write(
        &mut self,
        owner: InstanceId,
        base: Value,
        key: Selector,
        mut value: Value,
    ) {
        if key == Member(Data, Property::Element) && value.ty == Ty::DYNAMIC {
            let array = self.types.strip_nullish(base.ty).0;
            if let Some(Layout::Array(element)) = self.types.layout(array)
                && self.types.object_of(array).is_none()
                && self.types.fixes_layout(element)
            {
                value.ty = element;
            }
        }
        self.types.keep_records(base.ty);
        self.for_origins(base.origin, |solver, base| {
            if let Some(record) = solver.allocation_record(base) {
                solver.types.keep_records(record);
            }
        });
        let origin = base.origin;
        let target = match origin {
            Provenance::Known(Members::One(id))
                if matches!(self.facts.origins.objects[id].name, Origin::Alloc(_)) =>
            {
                Some(id)
            }
            _ => None,
        };
        let site = self.body(owner);
        let native = key == Selector::Prototype && self.may_resolve_natively(base);
        let receivers = self.written_objects(base);
        if !matches!(key, Member(_, Property::Element | Property::Item(_))) {
            let mut written = Homes::default();
            for &receiver in &receivers {
                written.insert(self.direct_homes(self.types.kind(receiver)));
            }
            self.facts.reach(written);
        }
        self.facts.changes.install(
            site,
            origin,
            key.change(self.types, &receivers, native),
            &mut self.facts.subscriptions,
            &mut self.facts.pending,
        );
        let write = self.write_effect(origin, target, key);
        self.update_storage(owner, origin, key, value, write);
    }

    /// The types of the objects that a write can change. Origins list them where the type does not.
    fn written_objects(&self, base: Value) -> Vec<Ty> {
        let types = self.types.alternatives(base.ty);
        let Provenance::Known(members) = base.origin else {
            return types.to_vec();
        };
        if base.ty != Ty::DYNAMIC || members == Members::Empty {
            return types.to_vec();
        }
        let mut ids = members.walk();
        std::iter::from_fn(|| ids.next(&self.facts.origins.sets))
            .map(|id| self.allocation_record(id))
            .collect::<Option<_>>()
            .unwrap_or_else(|| types.to_vec())
    }

    pub(super) fn body(&self, id: InstanceId) -> property::Body {
        let instance = &self.instances[id];
        property::Body {
            invocation: instance.invocation,
            runtime: self.index.in_runtime(instance.template),
            constructor: self
                .index
                .view(instance.template)
                .kind
                .constructs_instance(),
            hosted: instance.hosted,
        }
    }

    pub(super) fn apply_residual(&mut self, owner: InstanceId, key: Selector, value: Value) {
        let write = self.write_effect(Provenance::UNKNOWN, None, key);
        self.update_storage(owner, Provenance::UNKNOWN, key, value, write);
    }

    fn write_effect(
        &self,
        origin: Provenance,
        target: Option<OriginId>,
        key: Selector,
    ) -> Option<Write> {
        match key {
            Selector::Capture(local) => Some(Write::Local(self.index.locals.rows[local].id)),
            _ => key.write(origin.is_open(), target),
        }
    }

    pub(in crate::engine::solve) fn store(
        &mut self,
        owner: InstanceId,
        bases: Provenance,
        key: Selector,
        value: Value,
    ) {
        self.update_storage(owner, bases, key, value, None);
    }

    fn update_storage(
        &mut self,
        owner: InstanceId,
        bases: Provenance,
        key: Selector,
        value: Value,
        write: Option<Write>,
    ) {
        if let Some(write) = write {
            self.record_effect(owner, write);
        }
        if value == Value::pending(Ty::BOTTOM) && !matches!(key, Selector::Capture(_)) {
            return;
        }
        self.for_origins(bases, |solver, base| {
            let slot = solver.facts.slot(Target::Named(base), key);
            if write.is_some()
                || !matches!(solver.facts.origins.objects[base].name, Origin::Alloc(_))
            {
                solver.record_timing(Fact::Storage(slot));
            }
            // Escaping closures and exports can write a capture without a call in the
            // allocating body. Constrain its physical field without importing a foreign port.
            if !matches!(solver.facts.origins.objects[base].name, Origin::Alloc(_))
                && (matches!(key, Member(Data, _) | Selector::Absent(_))
                    || key.reconfigured().is_some())
            {
                let targets = solver.denoted_objects(owner, Provenance::one(base));
                solver.for_origins(targets, |solver, target| {
                    if let Some(property) = key.reconfigured() {
                        solver.reconfigure(target, property);
                        return;
                    }
                    let storage = solver.facts.slot(Target::Named(target), key);
                    solver.record_timing(Fact::Storage(storage));
                    if solver.write_loc(storage, value.ty) {
                        solver.constrain_layout(target, key, value.ty);
                    }
                });
            }
            if let Some(property) = key.reconfigured() {
                solver.reconfigure(base, property);
            }
            if !solver.facts.write_slot(solver.types, slot, value) {
                return;
            }
            solver.constrain_layout(base, key, value.ty);
            if solver.facts.origins.objects[base].visibility.exposed() {
                solver.expose(value.origin);
                solver.observe_exposed_slot(key, value.ty);
            }
        });
        if bases.is_open() {
            if (key.reconfigured()).is_some_and(|key| self.affects_array(key))
                && !self.index.in_runtime(self.instances[owner].template)
            {
                self.facts.add_source(DynamicSource::ReconfiguredArray);
            }
            let slot = self.facts.slot(Target::Residual(owner), key);
            self.record_timing(Fact::Storage(slot));
            self.expose(value.origin);
            self.facts.write_slot(self.types, slot, key.residual(value));
        }
    }

    fn allocated_object(&mut self, id: OriginId) -> Option<Ty> {
        match self.allocation_site(id) {
            Some(SiteResolution::ClassNew(class)) => Some(self.class_insts[class].ty),
            _ => (self.allocation_layout(id)).or_else(|| self.allocation_record(id)),
        }
    }

    /// A write through any reference to an allocated object changes the layout of the object.
    fn constrain_layout(&mut self, target: OriginId, key: Selector, value: Ty) {
        let Some(object) = self.allocated_object(target) else {
            return;
        };
        // An erased key and payload invalidate a proof without supplying a layout.
        let named = (key, value) != (Member(Data, Property::Any), Ty::DYNAMIC);
        if named && key.overlaps(Member(Data, Property::Element), self.types) {
            self.push_element(object, value);
        }
        if named
            && let (Member(Data, _), Some(Layout::Dictionary(_))) = (key, self.types.layout(object))
        {
            self.write_field(object, None, value);
        }
        if let (Member(Data, key), Some(Layout::Record(slots))) = (key, self.types.layout(object))
            && !(self.types.object_slice(slots).iter())
                .any(|slot| key == Property::Field(slot.name))
        {
            self.types.unlist(object);
        }
        if matches!(key, Member(Data, _) | Selector::Absent(_)) {
            for field in self.own_fields(object) {
                if key.overlaps(Member(Data, Property::Field(field.name)), self.types) {
                    let name = self.types.name_str(field.name).to_owned();
                    self.write_field(object, Some(&name), value);
                }
            }
        }
    }

    pub(super) fn for_origins(
        &mut self,
        origin: Provenance,
        mut visit: impl FnMut(&mut Self, OriginId),
    ) {
        let mut ids = origin.members().walk();
        while let Some(id) = ids.next(&self.facts.origins.sets) {
            visit(self, id);
        }
    }
}
