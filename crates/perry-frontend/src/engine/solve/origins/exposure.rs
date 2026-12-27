//! Exposed storage is indexed in the scope that can name it. Calls substitute
//! those names before a retained operation can reach the caller's objects.
use super::*;
use crate::engine::types::PropertiesId;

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
                let affects = match self.allocation_site(base) {
                    Some(SiteResolution::ResultType(ty))
                        if matches!(
                            self.types.layout(ty),
                            Some(Layout::Tuple(_) | Layout::Array(_))
                        ) =>
                    {
                        self.affects_array(key)
                    }
                    Some(SiteResolution::ResultType(ty)) => {
                        (self.types.closed_record(ty)).is_some_and(|slots| self.reaches(key, slots))
                    }
                    Some(SiteResolution::TypedArray(_)) => self.affects_array(key),
                    _ => false,
                };
                if affects {
                    self.facts.require_properties(base);
                }
            }
            Origin::Input(owner, Port::Parameter(_) | Port::Receiver) => {
                let array = self.affects_array(key);
                if array {
                    self.facts.require_properties(base);
                }
                // Boxed callbacks can be reached without a direct edge to their caller.
                if !self.instances[owner].invocation.boxed() {
                    return;
                }
                self.facts.modified(Change::Descriptor, key);
                if array {
                    self.facts.add_source(DynamicSource::ReconfiguredArray);
                }
            }
            _ => {}
        }
    }

    pub(in crate::engine::solve) fn mutate(
        &mut self,
        owner: InstanceId,
        base: Value,
        key: Selector,
        value: Value,
    ) {
        for ty in self.types.alternatives(base.ty).to_vec() {
            match self.types.receivers(ty) {
                Some(named) => {
                    let needs = if named == ty {
                        key.needs(self.types)
                    } else {
                        key.dynamic_needs(self.types)
                    };
                    self.reshape(named, needs);
                }
                None if self.runs_natively(owner) || self.holds_parsed_text(base.origin) => {}
                None => self.reshape_dynamic(key),
            }
        }
        self.publish_write(owner, base, key, value);
    }

    fn holds_parsed_text(&self, origin: Provenance) -> bool {
        let Provenance::Known(members) = origin else {
            return false;
        };
        let mut ids = members.walk();
        members != Members::Empty
            && std::iter::from_fn(|| ids.next(&self.facts.origins.sets))
                .all(|id| self.created_data(id) == Some(DataSource::Text))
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
            Selector::Reentry => Some(Write::Reentry),
            Member(Data, Property::Any) if origin.is_open() => Some(Write::Reentry),
            Member(_, prop) | Selector::Absent(prop) => Some(Write::Property(target, prop)),
            Selector::Prototype => Some(Write::Property(target, Property::Any)),
            _ => None,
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
                && matches!(key, Member(Data, _) | Selector::Absent(_))
            {
                let targets = solver.denoted_objects(owner, Provenance::one(base));
                solver.for_origins(targets, |solver, target| {
                    let storage = solver.facts.slot(Target::Named(target), key);
                    solver.record_timing(Fact::Storage(storage));
                    let changed = solver.write_loc(storage, value.ty);
                    solver.constrain_layout(owner, target, key, value, changed);
                });
            }
            if let Some(property) = key.reconfigured() {
                solver.reconfigure(base, property);
            }
            if let Origin::Input(input, Port::Parameter(_) | Port::Receiver) =
                solver.facts.origins.objects[base].name
                && solver.instances[input].invocation.boxed()
            {
                solver.reshape_dynamic(key);
            }
            let changed = solver.facts.write_slot(solver.types, slot, value);
            solver.constrain_layout(owner, base, key, value, changed);
            if !changed {
                return;
            }
            if solver.facts.origins.objects[base].visibility.exposed() {
                solver.expose(value.origin);
                solver.observe_exposed_slot(key, value.ty);
            }
        });
        if bases.is_open() {
            let slot = self.facts.slot(Target::Residual(owner), key);
            self.record_timing(Fact::Storage(slot));
            self.expose(value.origin);
            self.facts.write_slot(self.types, slot, key.residual(value));
        }
    }

    /// A write through any reference to an allocated object changes the layout of the object.
    fn constrain_layout(
        &mut self,
        writer: InstanceId,
        target: OriginId,
        key: Selector,
        value: Value,
        changed: bool,
    ) {
        // An erased key and payload invalidate a proof without supplying a layout.
        let writes_items = (key, value.ty) != (Member(Data, Property::Any), Ty::DYNAMIC)
            && key.overlaps(Member(Data, Property::Element), self.types);
        // A list can need boxed items although the stored value stays the same.
        if !changed && !(writes_items && self.types.may_reference(value.ty)) {
            return;
        }
        let object = match self.allocation_site(target) {
            Some(SiteResolution::ClassNew(class)) => Some(self.class_insts[class].ty),
            _ => (self.allocation_layout(target)).or_else(|| self.allocation_record(target)),
        };
        let Some(object) = object else { return };
        if writes_items {
            if self.needs_array_properties(writer, value.ty, value.origin) {
                self.push_element(object, Ty::DYNAMIC);
            } else if changed {
                self.push_element(object, value.ty);
            }
        }
        if changed && matches!(key, Member(Data, _) | Selector::Absent(_)) {
            for field in self.own_fields(object) {
                if key.overlaps(Member(Data, Property::Field(field.name)), self.types) {
                    let name = self.types.name_str(field.name).to_owned();
                    self.write_field(object, Some(&name), value.ty);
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
