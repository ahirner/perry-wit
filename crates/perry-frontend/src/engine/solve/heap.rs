use super::effects::{Added, Place, Stored};
use super::property::{Change, Edit, Probe, Reach};
use super::*;
use crate::narrowing::Segment;

#[derive(Default)]
struct History {
    edits: Vec<Edit>,
    exposed: bool,
}

#[derive(Default)]
pub(super) struct Heap {
    objects: HashMap<Ty, History>,
    stores: Vec<(Edit, Ty)>,
}

impl Property {
    pub(super) fn computed(types: &mut TypeTable, ctx: &Context, ty: Ty) -> Option<Self> {
        match types.kind(ty) {
            TyKind::Bottom => None,
            TyKind::Literal(name) => Some(Self::Field(types.intern_symbol(ctx, name))),
            TyKind::Symbol => Some(Self::AnySymbol),
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => Some(Self::Element),
            _ if types.scalar_or_absent(ty) => Some(Self::Text),
            _ => Some(Self::Any),
        }
    }
}

impl Heap {
    pub(super) fn hides(&self, object: Ty) -> bool {
        (self.objects.get(&object)).is_none_or(|history| !history.exposed)
    }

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

    pub(super) fn may_redefine(&self, object: Ty) -> bool {
        self.objects.get(&object).is_some_and(|history| {
            history.exposed
                || (history.edits.iter())
                    .any(|(change, _)| matches!(change, Change::Descriptor | Change::Accessor))
        })
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn publish_effects(&mut self, added: Added) {
        for &(function, (_, when)) in &added.kept {
            if when == When::BeforeReturn {
                self.facts.mark(Fact::Effects(function));
            }
        }
        for (function, (write, _)) in added.kept.into_iter().chain(added.summarized) {
            self.publish_write(function, write);
        }
    }

    fn publish_write(&mut self, function: InstanceId, write: Write) {
        let Write::Edit(place, edit, stored) = write else {
            return;
        };
        match place {
            Place::Object(object, reach) => {
                let (ty, needs) = stored.storage(reach, edit, self.types);
                let object = self.reshape(object, needs);
                self.note_edit(object, edit);
                self.constrain_layout(object, edit, ty);
            }
            Place::Fresh => self.facts.publish(Reach::Named, edit),
            Place::Dynamic => self.edit_any(edit, stored),
            Place::Parameter(_) | Place::Receiver if self.instances[function].detached => {
                self.edit_any(edit, stored);
            }
            _ => {}
        }
    }

    pub(super) fn detach(&mut self, function: InstanceId) {
        if self.runs_natively(function)
            || std::mem::replace(&mut self.instances[function].detached, true)
        {
            return;
        }
        for (write, _) in self.effects.all(function).to_vec() {
            self.publish_write(function, write);
        }
    }

    fn edit_any(&mut self, (change, key): Edit, stored: Stored) {
        let edit = property::filed((change, key));
        self.facts.publish(Reach::Dynamic, edit);
        let (ty, needs) = stored.storage(Reach::Dynamic, edit, self.types);
        self.reshape_dynamic(needs);
        let store = (edit, ty);
        if self.heap.stores.contains(&store) {
            return;
        }
        self.heap.stores.push(store);
        let exposed: Vec<_> = (self.heap.objects.iter())
            .filter(|(_, history)| history.exposed)
            .map(|(&object, _)| object)
            .collect();
        for object in exposed {
            self.constrain_layout(object, edit, ty);
        }
    }

    fn receive_stores(&mut self, object: Ty) {
        if !self.private_rows.contains(object.index()) {
            for (edit, value) in self.heap.stores.clone() {
                self.constrain_layout(object, edit, value);
            }
        }
    }

    pub(super) fn note_edit(&mut self, object: Ty, edit: Edit) {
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
    }

    fn constrain_layout(&mut self, object: Ty, (change, key): Edit, value: Ty) {
        if Probe::Holes.answered_by((change, key), self.types) && self.type_may_be_array(object) {
            self.facts.observe(Observation::SparseArrays);
        }
        let value = match change {
            Change::Value => value,
            Change::Absent => Ty::VOID,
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

    pub(super) fn expose(&mut self, object: Ty) {
        let object = self.types.canonical(object);
        let history = self.heap.objects.entry(object).or_default();
        if !std::mem::replace(&mut history.exposed, true) {
            self.facts.mark(Fact::Edits(object));
            self.settle_dynamic(object);
            self.receive_stores(object);
        }
    }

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
        self.facts.listen(reader, Fact::Edits(object));
        (self.heap.objects.get(&object)).is_some_and(|history| history.exposed)
    }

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

    pub(super) fn copy_shape(&mut self, reader: InstanceId, ty: Ty) -> Option<Vec<ObjectProp>> {
        self.shape(reader, ty, Change::Integrity)
    }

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

    pub(super) fn note_parsed(&mut self, ty: Ty, input: &Expr) {
        let mut positions = Vec::new();
        let mut records = Vec::new();
        self.types.holds(ty, &mut |types, item| {
            match types.layout(item) {
                Some(Layout::Record(_)) => records.push(item),
                Some(Layout::Tuple(_)) => positions.push(item),
                _ => {}
            }
            false
        });
        let edit = (Change::Undeclared, Property::Any);
        for item in records {
            self.note_edit(item, edit);
        }
        if positions.is_empty()
            || matches!(input, Expr::String(text)
            if serde_json::from_str(text).is_ok_and(|value| self.exact_widths(ty, &value)))
        {
            return;
        }
        let needs = property::Needs::of(Reach::Named, edit, self.types);
        for item in positions {
            let array = self.reshape(item, needs);
            self.push_element(array, Ty::DYNAMIC);
            self.note_edit(item, edit);
        }
    }

    fn exact_widths(&self, ty: Ty, value: &serde_json::Value) -> bool {
        use serde_json::Value;
        self.types
            .alternatives(ty)
            .iter()
            .all(|&arm| match (self.types.layout(arm), value) {
                (Some(Layout::Tuple(slots)), Value::Array(values)) => {
                    let items = self.types.ty_slice(slots);
                    perry_mir::sequence::fixed(items.len(), Some(values.len()))
                        && values
                            .iter()
                            .zip(items)
                            .all(|(v, &slot)| self.exact_widths(slot, v))
                }
                (Some(Layout::Array(item)), Value::Array(values)) => {
                    values.iter().all(|v| self.exact_widths(item, v))
                }
                (None, _) | (_, Value::Null) => true,
                _ => false,
            })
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

    pub(super) fn can_clone_layout(&mut self, reader: InstanceId, ty: Ty) -> bool {
        use perry_mir::{CloneMethod, TypedArrayOps, ValueKind};
        let mut carrier = None;
        for arm in self.types.alternatives(ty).to_vec() {
            let kind = match self.types.kind(arm) {
                TyKind::Layout(Layout::Array(item)) => {
                    let object = self.types.canonical(arm);
                    let length = Property::Field(self.types.intern_name("length"));
                    if !self.types.scalar_or_absent(item)
                        || !self.every_edit(reader, object, |(change, key)| {
                            change == Change::Absent || key.is_of_list(length)
                        })
                    {
                        return false;
                    }
                    ValueKind::Array
                }
                TyKind::Layout(Layout::Record(_)) => {
                    if self.copy_shape(reader, arm).is_none_or(|fields| {
                        fields
                            .iter()
                            .any(|field| !self.types.scalar_or_absent(field.ty))
                    }) {
                        return false;
                    }
                    ValueKind::Record
                }
                TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never => continue,
                other => {
                    let Some(kind) = other.scalar().or_else(|| other.native()) else {
                        return false;
                    };
                    if matches!(
                        kind.clone_method(TypedArrayOps::of(kind)),
                        CloneMethod::Graph
                    ) {
                        return false;
                    }
                    kind
                }
            };
            if carrier.replace(kind).is_some_and(|held| held != kind) {
                return false;
            }
        }
        true
    }

    fn replaces(
        &mut self,
        reader: InstanceId,
        object: Ty,
        segment: Segment<'_>,
        write: Write,
    ) -> bool {
        let field = match segment {
            Segment::Field(name) => Property::Field(self.types.intern_name(name)),
            Segment::Item(n) => Property::Item(n),
        };
        let length = matches!(segment, Segment::Field("length"));
        match write {
            Write::Local(_) => false,
            Write::Reentry => {
                self.changed(reader, object, Probe::Overwritten(field))
                    || length && self.changed(reader, object, Probe::Overwritten(Property::Element))
            }
            Write::Edit(place, edit, _) => {
                let boxed = self.is_boxed(object);
                let reaches = match place {
                    Place::Object(edited, _) => boxed || self.types.canonical(edited) == object,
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

    fn fresh_binding(&self, id: LocalId) -> bool {
        let Some(init) = self.index.locals.stable_value(id) else {
            return false;
        };
        let value = match init {
            Expr::Call { callee, .. } if let Expr::FuncRef(f) = callee.as_ref() => {
                let Some(t) = self.index.template_of_func(*f) else {
                    return false;
                };
                let [Stmt::Return(Some(value), _)] = self.index.view(t).body else {
                    return false;
                };
                value
            }
            _ => init,
        };
        match value {
            Expr::Object(_)
            | Expr::Array(..)
            | Expr::ObjectSpread { .. }
            | Expr::ArraySpread(_) => true,
            Expr::New { .. } if self.index.expressions.object_fields(value).is_some() => true,
            Expr::New { .. } => self.referenced_class(value).is_some_and(|id| {
                let class = self.index.class(id).declaration;
                class.constructor.is_none()
                    && class.extends_name.is_none()
                    && class.extends_expr.is_none()
            }),
            _ => false,
        }
    }

    pub(super) fn overwrites_path<'s>(
        &mut self,
        reader: InstanceId,
        root: Option<LocalId>,
        fields: impl Iterator<Item = Segment<'s>>,
        write: Write,
        receiver: Option<LocalId>,
    ) -> bool {
        let distinct = root
            .zip(receiver)
            .is_some_and(|(a, b)| a != b && self.fresh_binding(a) && self.fresh_binding(b));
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
        // Separate allocations can still contain the same object.
        for (depth, segment) in fields.enumerate() {
            let mut held = Ty::BOTTOM;
            for arm in self.types.alternatives(ty).to_vec() {
                if !self.may_be_object(arm) {
                    continue;
                }
                if (depth != 0 || !distinct) && self.replaces(reader, arm, segment, write) {
                    return true;
                }
                let slot = match segment {
                    Segment::Field(name) => builtins::property_type(self.types, arm, name),
                    Segment::Item(n) => builtins::index_type(self.types, arm, Some(n as usize)),
                };
                if slot.is_none() && self.types.class_of(arm).is_some() && write == Write::Reentry {
                    return true;
                }
                held = self.types.join(held, slot.unwrap_or(Ty::DYNAMIC));
            }
            ty = held;
        }
        false
    }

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

    pub(super) fn box_receiver(&mut self, reader: InstanceId, receiver: Ty, name: &str) {
        let key = Property::Field(self.types.intern_name(name));
        if self.runs_accessor(reader, receiver, key) {
            self.make_dynamic(receiver);
        } else {
            self.view_dynamic(receiver);
        }
    }
}
