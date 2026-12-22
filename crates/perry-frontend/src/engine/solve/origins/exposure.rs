//! Exposed storage is indexed in the scope that can name it. Calls substitute
//! those names before a retained operation can reach the caller's objects.
use super::*;
use perry_mir::worklist::read_slice;

mod closure;

impl closure::ExposeTarget for Solver<'_, '_> {
    fn is_exposed(&self, id: OriginId) -> bool {
        self.facts.origins.objects[id].visibility.exposed()
    }

    fn expose_object(&mut self, id: OriginId, outgoing: &mut Vec<Members>) {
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
            outgoing.push(self.facts.input(owner, Port::Class(parent, home)).members());
        }
        let mut rows = Cursor::All(self.facts.origins.objects[id].slots);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            let value = self.facts.values[slot];
            let members = value.origin.members();
            if members != Members::Empty {
                outgoing.push(members);
            }
            self.observe_exposed_slot(key, value.ty);
        }
    }
}

impl Solver<'_, '_> {
    fn with_exposure_dag<R>(
        &mut self,
        f: impl FnOnce(&mut closure::OriginDag<'_>, &mut Bitmap, &mut Self) -> R,
    ) -> R {
        let sets = std::mem::take(&mut self.facts.origins.sets);
        let mut marks = std::mem::take(&mut self.facts.origins.exposed_sets);
        let (nodes, words) = sets.view();
        let mut dag = closure::OriginDag {
            nodes: read_slice(nodes),
            words: read_slice(words),
        };
        let out = f(&mut dag, &mut marks, self);
        debug_assert_eq!(self.facts.origins.sets.len(), 0);
        self.facts.origins.sets = sets;
        self.facts.origins.exposed_sets = marks;
        out
    }

    #[inline]
    pub(in crate::engine::solve) fn expose(&mut self, bases: Provenance) {
        let root = bases.members();
        match root {
            Members::Empty => return,
            Members::One(id) if self.facts.origins.objects[id].visibility.exposed() => return,
            Members::Set(id) if self.facts.origins.exposed_sets.contains(id.index()) => return,
            _ => {}
        }
        self.with_exposure_dag(|dag, marks, solver| {
            closure::close(dag, marks, solver, root);
        });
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

    fn reconfigure(&mut self, base: OriginId, key: Property) {
        match self.facts.origins.objects[base].name {
            Origin::Alloc(Site {
                operation: Operation::External(_),
                ..
            }) if self.affects_array(key) => self.facts.require_properties(base),
            Origin::Alloc(_) => {
                let affects = match self.allocation_site(base) {
                    Some(SiteResolution::ResultType(ty))
                        if matches!(self.types.kind(ty), TyKind::Tuple(_)) =>
                    {
                        self.affects_array(key)
                    }
                    Some(SiteResolution::ResultType(ty)) => {
                        self.types.closed_record(ty).is_some_and(|fields| {
                            self.types
                                .object_slice(fields)
                                .iter()
                                .any(|f| key.overlaps(Property::Field(f.name), self.types))
                        })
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
                let name = match key {
                    Property::Field(name) => Some(name),
                    _ => None,
                };
                if self.facts.origins.escaped_accessors.insert(name) {
                    self.facts.mark(Fact::EscapedAccessor(name));
                }
                if array {
                    self.facts.add_source(DynamicSource::ReconfiguredArray);
                }
            }
            _ => {}
        }
    }

    /// The effect carries the element after conversion to a fixed array view.
    /// The assignment expression itself still returns its original operand.
    pub(in crate::engine::solve) fn mutate(
        &mut self,
        owner: InstanceId,
        base: Value,
        key: Selector,
        mut value: Value,
    ) {
        if key == Member(Data, Property::Element) && value.ty == Ty::DYNAMIC {
            let array = self.types.strip_nullish(base.ty).0;
            if let TyKind::Array(element) = self.types.kind(array)
                && self.types.tracked_array(array).is_none()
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
        // A direct call substitutes the actual receiver. A boxed function or
        // constructor can also run without an edge back to this object.
        let inst = &self.instances[owner];
        let site = sites::Writer {
            invocation: inst.invocation,
            runtime: self.index.in_runtime(inst.template),
            constructor: self.index.view(inst.template).kind.constructs_instance(),
        };
        if let Some(source) =
            key.indirect_write(self.types, origin, target, site, self.iterator_key)
        {
            self.facts.add_source(source);
        }
        let write = self.write_effect(origin, target, key);
        self.update_storage(owner, origin, key, value, write);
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
            if let Origin::Load(_, Selector::Capture(local), _) =
                solver.facts.origins.objects[base].name
                && matches!(key, Member(Data, Property::Field(_)) | Selector::Absent(_))
                && let Some(binding) = solver.local_location(owner, local)
            {
                let targets = solver.subscribed_value(owner, binding).0.origin;
                solver.for_origins(targets, |solver, target| {
                    if matches!(solver.facts.origins.objects[target].name, Origin::Alloc(_)) {
                        let storage = solver.facts.slot(Target::Named(target), key);
                        solver.record_timing(Fact::Storage(storage));
                        solver.write_loc(storage, value.ty);
                    }
                });
            }
            if let Member(Getter | Setter, property) | Selector::Reconfigured(property) = key
                && !matches!(property, Property::AnySymbol | Property::Symbol(_))
            {
                solver.reconfigure(base, property);
            }
            let changed = solver.facts.write_slot(solver.types, slot, value);
            // An erased key and payload invalidate a proof without supplying a layout.
            if (changed || solver.types.may_reference(value.ty))
                && key.overlaps(Member(Data, Property::Element), solver.types)
                && (key != Member(Data, Property::Any) || value.ty != Ty::DYNAMIC)
                && let Some(array) = solver.allocation_layout(base)
                && let Some(loc) = solver.types.array_storage_loc(array)
            {
                let (root, stored) = solver.facts.read_layout(loc);
                if solver.needs_array_properties(owner, stored, value.origin) {
                    solver.facts.set(root, Ty::DYNAMIC);
                } else if changed {
                    let recursive = matches!(solver.types.kind(array), TyKind::Cell { .. })
                        && solver.types.kind(value.ty).is_array_cell()
                        && value.origin == Provenance::one(base);
                    solver.write_cell(loc, if recursive { array } else { value.ty });
                }
            }
            if !changed {
                return;
            }
            let aliases_field = match key {
                Member(Data, Property::Index)
                | Member(Data, Property::Element)
                | Member(Data, Property::Item(_))
                | Selector::Absent(_) => true,
                Member(Data, Property::Field(_)) => value.ty == Ty::VOID,
                _ => false,
            };
            if aliases_field
                && let Some(SiteResolution::ClassNew(class)) = solver.allocation_site(base)
            {
                let instance = &solver.class_insts[class];
                let fields = &solver.index.class(instance.class).fields;
                for (&(field, _), loc) in fields.iter().zip(instance.field_locs.locations()) {
                    let name = solver.types.intern_name(&field.name);
                    if hir_compat::hidden_field(field)
                        || !key.overlaps(Member(Data, Property::Field(name)), solver.types)
                    {
                        continue;
                    }
                    let needed = field_storage(solver.types, solver.facts[loc], value.ty);
                    solver.facts.write(solver.types, loc, needed);
                }
            }
            let exposed = solver.with_exposure_dag(|dag, marks, solver| {
                closure::expose_written(dag, marks, solver, base, value.origin.members())
            });
            if exposed {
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
