//! Which objects a write changes, and what stays known about an object after it.
//!
//! A type names the objects that it describes, so a write through it changes those objects. A
//! write through a value of unknown type changes what the caller supplied, or any object that
//! dynamic code can hold.
use super::effects::{Added, Place, Stored};
use super::property::{Change, Edit, Needs, Probe, Reach};
use super::*;

#[derive(Default)]
struct History {
    edits: Vec<Edit>,
    /// Dynamic code can hold the object and write to it.
    exposed: bool,
}

#[derive(Default)]
pub(super) struct Heap<'h> {
    objects: HashMap<Ty, History>,
    /// What code stores in objects of unknown type.
    stores: Vec<(Edit, Ty)>,
    pub(super) initializers: HashMap<LocalIdx, &'h Expr>,
}

impl Property {
    pub(in crate::engine) fn symbol(types: &mut TypeTable, expr: &Expr) -> Self {
        match expr.known_symbol() {
            Some(name) => Self::Symbol(types.intern_name(&name)),
            None => Self::AnySymbol,
        }
    }

    /// The property that a computed key of type `ty` names.
    pub(super) fn computed(types: &mut TypeTable, ctx: &Context, ty: Ty) -> Option<Self> {
        match types.kind(ty) {
            TyKind::Bottom => None,
            TyKind::Literal(name) => Some(Self::Field(types.intern_symbol(ctx, name))),
            TyKind::Symbol => Some(Self::AnySymbol),
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => Some(Self::Element),
            _ if types.converts_to_text(ty) => Some(Self::Text),
            _ => Some(Self::Any),
        }
    }
}

impl Heap<'_> {
    /// Whether dynamic code holds no reference to the object yet.
    pub(super) fn hides(&self, object: Ty) -> bool {
        (self.objects.get(&object)).is_none_or(|history| !history.exposed)
    }

    /// Whether a write can give the object the property.
    pub(super) fn may_add(&self, types: &TypeTable, object: Ty, key: Property) -> bool {
        let adds = |&(change, written): &Edit| {
            matches!(
                change,
                Change::Value | Change::Descriptor | Change::Accessor
            ) && written.overlaps(key, types)
        };
        self.objects.get(&object).is_some_and(|history| {
            history.edits.iter().any(adds)
                || history.exposed && self.stores.iter().any(|(edit, _)| adds(edit))
        })
    }

    /// Whether a definition can change the attributes of a property of the object.
    pub(super) fn may_redefine(&self, object: Ty) -> bool {
        self.objects.get(&object).is_some_and(|history| {
            history.exposed
                || (history.edits.iter())
                    .any(|(change, _)| matches!(change, Change::Descriptor | Change::Accessor))
        })
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn publish_writes(&mut self, added: Added) {
        for function in added.grown {
            self.facts.mark(Fact::Effects(function));
        }
        for (function, write) in added.writes {
            let Write::Edit(place, edit, stored) = write else {
                continue;
            };
            match place {
                Place::Object(object) => self.edit_object(object, edit, stored),
                Place::Fresh => self.facts.publish(Reach::Named, edit),
                Place::Dynamic => self.edit_any(edit, stored),
                Place::Parameter(_) | Place::Receiver if self.instances[function].detached => {
                    self.edit_any(edit, stored);
                }
                _ => {}
            }
        }
    }

    /// The function can run from now on without a call that supplies its parameters.
    pub(super) fn detach(&mut self, function: InstanceId) {
        if self.runs_natively(function)
            || std::mem::replace(&mut self.instances[function].detached, true)
        {
            return;
        }
        let writes = self
            .effects
            .all(function)
            .map(|write| (function, write))
            .collect();
        self.publish_writes(Added {
            writes,
            ..Added::default()
        });
    }

    fn edit_any(&mut self, (change, key): Edit, stored: Stored) {
        let edit = property::filed((change, key));
        self.facts.publish(Reach::Dynamic, edit);
        self.reshape_dynamic(Needs::of_dynamic(edit, self.types));
        let store = (edit, stored.ty());
        if self.heap.stores.contains(&store) {
            return;
        }
        self.heap.stores.push(store);
        let exposed: Vec<_> = (self.heap.objects.iter())
            .filter(|(_, history)| history.exposed)
            .map(|(&object, _)| object)
            .collect();
        for object in exposed {
            self.constrain_layout(object, edit, store.1);
        }
    }

    /// Dynamic code stores in the object what it stores in any.
    fn receive_stores(&mut self, object: Ty) {
        if !self.private_rows.contains(object.index()) {
            for (edit, value) in self.heap.stores.clone() {
                self.constrain_layout(object, edit, value);
            }
        }
    }

    pub(super) fn edit_object(&mut self, object: Ty, edit: Edit, stored: Stored) {
        let object = self.types.canonical(object);
        let history = self.heap.objects.entry(object).or_default();
        let (change, key) = edit;
        let edit = property::filed((change, key));
        if !history.edits.contains(&edit) {
            history.edits.push(edit);
            self.facts.mark(Fact::Edits(object));
            self.facts.publish(Reach::Named, edit);
            if change != Change::Undeclared {
                self.types.keep_records(object);
            }
            if !key.names_element() {
                self.facts.reach(self.direct_homes(self.types.kind(object)));
            }
        }
        if stored != Stored::Placed {
            self.reshape(object, Needs::of_dynamic(edit, self.types));
            self.constrain_layout(object, edit, stored.ty());
        }
    }

    /// A write through any reference to an object changes the layout of the object.
    pub(super) fn constrain_layout(&mut self, object: Ty, (change, key): Edit, value: Ty) {
        let value = match change {
            Change::Value => value,
            Change::Absent => {
                if self.type_may_be_array(object) && key.overlaps(Property::Element, self.types) {
                    self.facts.add_source(DynamicSource::SparseArrays);
                }
                Ty::VOID
            }
            _ => return,
        };
        if self.types.is_open(value) {
            return;
        }
        if change == Change::Value {
            if let (Property::Entry(slot), Some(Layout::Collection { .. })) =
                (key, self.types.layout(object))
            {
                self.write_slot(object, slot as usize, value);
            }
            if key.overlaps(Property::Element, self.types) {
                self.push_element(object, value);
            }
            if let Some(Layout::Dictionary(_)) = self.types.layout(object) {
                self.write_field(object, None, value);
            }
        }
        for field in self.own_fields(object) {
            if key.overlaps(Property::Field(field.name), self.types) {
                let name = self.types.name_str(field.name).to_owned();
                self.write_field(object, Some(&name), value);
            }
        }
    }

    /// Dynamic code can hold the object from now on.
    pub(super) fn expose(&mut self, object: Ty) {
        let object = self.types.canonical(object);
        let history = self.heap.objects.entry(object).or_default();
        if !std::mem::replace(&mut history.exposed, true) {
            self.facts.mark(Fact::Edits(object));
            self.settle_dynamic(object);
            self.receive_stores(object);
        }
    }

    /// Whether dynamic code can hold the object that `object` has become.
    pub(super) fn follow_object(&mut self, object: Ty) -> bool {
        let current = self.types.canonical(object);
        if current != object
            && let Some(history) = self.heap.objects.remove(&object)
        {
            let row = self.heap.objects.entry(current).or_default();
            for edit in history.edits {
                if !row.edits.contains(&edit) {
                    row.edits.push(edit);
                }
            }
            row.exposed |= history.exposed;
            self.facts.mark(Fact::Edits(object));
            self.facts.mark(Fact::Edits(current));
        }
        let exposed = (self.heap.objects.get(&current)).is_some_and(|history| history.exposed);
        if exposed {
            self.receive_stores(current);
        }
        exposed
    }

    pub(super) fn is_exposed(&mut self, reader: InstanceId, object: Ty) -> bool {
        self.facts.subscriptions.read(reader, Fact::Edits(object));
        (self.heap.objects.get(&object)).is_some_and(|history| history.exposed)
    }

    /// Whether an edit can answer `probe` for a value of type `ty`.
    pub(super) fn changed(&mut self, reader: InstanceId, ty: Ty, probe: Probe) -> bool {
        for arm in self.types.alternatives(ty).to_vec() {
            if !self.may_be_object(arm) {
                continue;
            }
            if self.is_boxed(arm) {
                if self
                    .facts
                    .published(self.types, reader, Reach::Named, probe)
                {
                    return true;
                }
                continue;
            }
            let exposed = self.is_exposed(reader, arm);
            let edits = self
                .heap
                .objects
                .get(&arm)
                .map(|history| &history.edits[..]);
            if (edits.unwrap_or_default().iter()).any(|&edit| probe.answered_by(edit, self.types))
                || exposed
                    && self
                        .facts
                        .published(self.types, reader, Reach::Dynamic, probe)
            {
                return true;
            }
        }
        false
    }

    pub(super) fn gains_member(&mut self, reader: InstanceId, ty: Ty, name: &str) -> bool {
        let key = Property::Field(self.types.intern_name(name));
        self.changed(reader, ty, Probe::Member(key))
    }

    /// The fields of a record, if its layout shows every property that it can have.
    pub(super) fn copy_shape(&mut self, reader: InstanceId, ty: Ty) -> Option<Vec<ObjectProp>> {
        self.shape(reader, ty, Change::Integrity)
    }

    /// Whether the layout of an object shows every property that can have code.
    pub(super) fn shows_code(&mut self, reader: InstanceId, ty: Ty) -> bool {
        let layout = self.types.layout(ty);
        if let Some(Layout::Record(_)) = layout {
            return self.shape(reader, ty, Change::Undeclared).is_some();
        }
        let holds_values = matches!(layout, Some(Layout::Dictionary(_)));
        let length = Property::Field(self.types.intern_name("length"));
        let object = self.types.canonical(ty);
        self.every_edit(reader, object, |(change, key)| match change {
            Change::Value => holds_values || key.is_of_list(length),
            Change::Descriptor | Change::Accessor | Change::Prototype => false,
            Change::Absent | Change::Integrity | Change::Undeclared => true,
        })
    }

    /// The fields of a record that only edits of its declared fields and `ignored` can change.
    fn shape(&mut self, reader: InstanceId, ty: Ty, ignored: Change) -> Option<Vec<ObjectProp>> {
        let fields = self.object_props_of(ty)?;
        let object = self.types.canonical(ty);
        let shown = |(change, key): Edit| match (change, key) {
            (Change::Value, Property::Field(name)) => fields.iter().any(|field| field.name == name),
            (Change::Absent | Change::Integrity, _) => true,
            _ => change == ignored,
        };
        self.every_edit(reader, object, shown).then_some(fields)
    }

    /// Records that a value of type `ty` was made from data.
    pub(super) fn note_parsed(&mut self, ty: Ty) {
        let mut parts = Vec::new();
        self.types.holds(ty, &mut |types, ty| {
            parts.extend(matches!(types.kind(ty), TyKind::Layout(Layout::Record(_))).then_some(ty));
            false
        });
        for part in parts {
            self.edit_object(part, (Change::Undeclared, Property::Any), Stored::Placed);
        }
    }

    fn every_edit(&mut self, reader: InstanceId, object: Ty, test: impl Fn(Edit) -> bool) -> bool {
        let exposed = self.is_exposed(reader, object);
        let edits = self
            .heap
            .objects
            .get(&object)
            .map(|history| &history.edits[..]);
        edits.unwrap_or_default().iter().all(|&edit| test(edit))
            && (!exposed || self.facts.all_published(reader, test))
    }

    /// Whether a value of type `ty` holds no object but itself.
    pub(super) fn holds_itself_only(&mut self, reader: InstanceId, ty: Ty) -> bool {
        let length = Property::Field(self.types.intern_name("length"));
        for arm in self.types.alternatives(ty).to_vec() {
            let parts = match self.types.layout(arm) {
                Some(Layout::Array(item)) => {
                    let object = self.types.canonical(arm);
                    let listed =
                        |(change, key): Edit| change == Change::Absent || key.is_of_list(length);
                    self.every_edit(reader, object, listed).then(|| vec![item])
                }
                Some(Layout::Record(_)) => self
                    .copy_shape(reader, arm)
                    .map(|fields| fields.into_iter().map(|field| field.ty).collect()),
                Some(_) => None,
                None if self.is_boxed(arm) => None,
                None => Some(Vec::new()),
            };
            if parts.is_none_or(|parts| parts.into_iter().any(|part| self.may_be_object(part))) {
                return false;
            }
        }
        true
    }

    /// Whether a write in the given place can replace the property `name` of `object`.
    fn replaces(&mut self, reader: InstanceId, object: Ty, name: &str, write: Write) -> bool {
        let field = Property::Field(self.types.intern_name(name));
        let length = name == "length";
        match write {
            Write::Local(_) => false,
            Write::Reentry => {
                self.changed(reader, object, Probe::Overwritten(field))
                    || length && self.changed(reader, object, Probe::Overwritten(Property::Item(0)))
            }
            Write::Edit(place, edit, _) => {
                let boxed = self.is_boxed(object);
                let reaches = match place {
                    Place::Object(edited) => boxed || self.types.canonical(edited) == object,
                    Place::Fresh => boxed,
                    Place::Parameter(_) | Place::Receiver | Place::Dynamic => {
                        boxed || self.is_exposed(reader, object)
                    }
                };
                reaches
                    && (Probe::Overwritten(field).answered_by(edit, self.types)
                        || length
                            && Probe::Overwritten(Property::Element).answered_by(edit, self.types))
            }
        }
    }

    /// Whether a write can change what the path read when a guard tested it.
    pub(super) fn overwrites_path<'s>(
        &mut self,
        reader: InstanceId,
        root: Option<LocalId>,
        fields: impl Iterator<Item = &'s str>,
        write: Write,
    ) -> bool {
        let mut ty = match root {
            Some(root) => {
                let slot = (self.index.local_idx(root))
                    .and_then(|local| self.local_location(reader, local));
                let Some(slot) = slot else { return true };
                self.read_slot(reader, slot)
            }
            None => match self.instances[reader].receiver {
                Some(Receiver::Class(class)) => self.class_insts[class].ty,
                Some(Receiver::Object(ty)) => ty,
                None => Ty::DYNAMIC,
            },
        };
        for name in fields {
            let mut held = Ty::BOTTOM;
            for arm in self.types.alternatives(ty).to_vec() {
                if !self.may_be_object(arm) {
                    continue;
                }
                if self.replaces(reader, arm, name, write) {
                    return true;
                }
                let slot = builtins::property_type(self.types, arm, name);
                if slot.is_none() && self.types.class_of(arm).is_some() && write == Write::Reentry {
                    return true;
                }
                held = self.types.join(held, slot.unwrap_or(Ty::DYNAMIC));
            }
            ty = held;
        }
        false
    }

    /// Whether an accessor that the program defines can run when code reads `key` of `ty`.
    pub(super) fn runs_accessor(&mut self, reader: InstanceId, ty: Ty, key: Property) -> bool {
        self.changed(reader, ty, Probe::Accessor(key))
            || self.is_boxed(ty)
                && self.index.classes.values().any(|class| {
                    (class.members.iter()).any(|(member, _)| {
                        member.kind != MemberKind::Method
                            && key.overlaps(
                                Property::Field(self.types.intern_name(member.name)),
                                self.types,
                            )
                    })
                })
    }

    /// Boxes a receiver for a read of the property `name`, which only an accessor keeps.
    pub(super) fn box_receiver(&mut self, reader: InstanceId, receiver: Ty, name: &str) {
        let key = Property::Field(self.types.intern_name(name));
        if self.runs_accessor(reader, receiver, key) {
            self.make_dynamic(receiver);
        } else {
            self.view_dynamic(receiver);
        }
    }
}
