//! The objects that values and declarations name, and the slots that receive values.
use super::*;
use crate::engine::types::TypeContext;
use perry_mir::iteration::IterableRecord;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(pub(super) Ty);

#[derive(Default)]
struct Outer {
    objects: Vec<Ty>,
    shares_empty: bool,
    /// The descriptions of objects outside of any cycle, which are alike on every path.
    acyclic: HashMap<Ty, Ty>,
    met_cycle: bool,
}

impl<'h> Solver<'h, '_> {
    /// The type of a value that `ty` describes. Its objects are those that `current` names in
    /// the same places, or new ones.
    pub(super) fn realize(&mut self, current: Ty, ty: Ty) -> Ty {
        let outer = self.types.enter_write(true);
        let realized = self.realize_within(current, ty, &mut Vec::new());
        self.types.enter_write(outer);
        realized
    }

    fn realize_within(&mut self, current: Ty, ty: Ty, within: &mut Vec<(Ty, Ty)>) -> Ty {
        let layout = match self.types.form(ty) {
            TyKind::Union(_) => {
                let mut arms = self.types.alternatives(ty).to_vec();
                for arm in &mut arms {
                    *arm = self.realize_within(current, *arm, within);
                }
                if arms == self.types.alternatives(ty) {
                    return self.types.canonical(ty);
                }
                return self.types.union(&arms);
            }
            TyKind::Layout(Layout::Function(_)) => return Ty::BOTTOM,
            TyKind::Layout(layout) if !self.types.is_partial(ty) => layout,
            _ => return ty,
        };
        if let Some(object) = self.declared_object(ty) {
            return object;
        }
        let owns_layout = match layout {
            Layout::Array(item) => !self.holds_integers(item),
            Layout::Tuple(_) | Layout::Promise(..) => true,
            Layout::Collection { class, .. } => class.record().is_some(),
            Layout::Record(_)
            | Layout::Dictionary(_)
            | Layout::Function(_)
            | Layout::Instance { .. } => false,
        };
        if !owns_layout {
            return ty;
        }
        if let Some(&(_, object)) = within.iter().find(|(described, _)| *described == ty) {
            return object;
        }
        if matches!(current, Ty::OPEN | Ty::DYNAMIC) {
            return current;
        }
        let peer = (self.types.alternatives(current).iter().copied())
            .find(|&arm| self.types.object_of(arm).is_some() && self.types.pairs(ty, arm));
        let object = peer.unwrap_or_else(|| self.types.allocate(None, ty));
        self.types.annotate(object, ty);
        within.push((ty, object));
        let held = self.types.layout(object);
        let layout = self.map_slots(layout, held, |solver, slot, held| {
            solver.realize_within(held.unwrap_or(Ty::BOTTOM), slot, within)
        });
        within.pop();
        self.types.store(object, layout);
        object
    }

    fn holds_integers(&self, ty: Ty) -> bool {
        (self.types.integer_domain(ty)).is_some()
    }

    fn declared_object(&mut self, ty: Ty) -> Option<Ty> {
        if self.types.is_partial(ty)
            || !matches!(
                self.types.form(ty),
                TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_))
            )
        {
            return None;
        }
        if let Some(object) = self.types.declared(ty) {
            return Some(object);
        }
        let object = self.types.allocate(None, Ty::OPEN);
        self.types.share(object);
        self.declare_layout(object, ty);
        Some(self.types.canonical(object))
    }

    pub(super) fn declared_entry(&mut self, ty: Ty) -> Option<Ty> {
        let declared = self.declared_type(ty);
        match self.types.layout(declared) {
            Some(Layout::Dictionary(item)) => Some(item),
            _ => None,
        }
    }

    pub(super) fn created(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) -> Ty {
        let Some(site) = self.index.expressions.index(expr) else {
            return ty;
        };
        let current = (self.inst_sites[inst].get(site)).and_then(|entry| entry.object);
        let object = self.realize(current.unwrap_or(Ty::BOTTOM), ty);
        if object != ty {
            self.inst_sites[inst].entry(site, SiteEntry::default).object = Some(object);
        }
        object
    }

    pub(super) fn place_at(&mut self, inst: InstanceId, expr: &Expr, object: Ty) {
        let Some(site) = self.index.expressions.index(expr) else {
            return;
        };
        let entry = self.inst_sites[inst].entry(site, SiteEntry::default);
        if let Some(previous) = entry.object.replace(object) {
            self.types.connect(previous, object);
        }
    }

    pub(super) fn constructed(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        layout: Layout,
    ) -> Result<Ty> {
        let object = self.site_object(inst, expr)?;
        self.types.store(object, layout);
        Ok(self.types.canonical(object))
    }

    fn site_object(&mut self, inst: InstanceId, expr: &Expr) -> Result<Ty> {
        if let Some(object) = self.site_mut(inst, expr)?.object {
            return Ok(object);
        }
        let object = self.types.allocate(None, Ty::OPEN);
        self.site_mut(inst, expr)?.object = Some(object);
        Ok(object)
    }

    /// The array that the expression creates. It also holds what code writes into it later.
    pub(super) fn created_array(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        element: Ty,
    ) -> Result<Ty> {
        let array = self.constructed(inst, expr, Layout::Array(Ty::BOTTOM))?;
        self.push_element(array, element);
        self.site_mut(inst, expr)?.resolution = Some(SiteResolution::TypedArray(array));
        Ok(array)
    }

    /// The collection that the expression creates. Its entries decide the slots declared `any`.
    pub(super) fn created_collection(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        declared: Ty,
    ) -> Result<Ty> {
        let object = self.site_object(inst, expr)?;
        self.types.annotate(object, declared);
        if let Some(layout) = self.types.layout(declared) {
            let held = self.types.layout(object);
            let layout = self.map_slots(layout, held, |solver, slot, held| {
                let held = held.unwrap_or(Ty::BOTTOM);
                if slot == Ty::DYNAMIC {
                    held
                } else {
                    solver.realize(held, slot)
                }
            });
            self.types.store(object, layout);
        }
        Ok(self.types.canonical(object))
    }

    pub(super) fn store_entry(&mut self, collection: Ty, values: &[Ty]) {
        for (position, &value) in values.iter().enumerate() {
            self.write_slot(collection, position, value);
        }
    }

    pub(super) fn annotate_lists(&mut self, declared: Ty, value: Ty) {
        let [declared, value] = [declared, value].map(|ty| self.types.strip_nullish(ty).0);
        if let Some(Layout::Array(item)) = self.types.layout(declared)
            && let Some(Layout::Array(slot)) = self.types.layout(value)
            && self.types.object_of(value).is_some()
            && self.types.annotation(value) == Ty::OPEN
        {
            self.types.annotate(value, declared);
            self.annotate_lists(item, slot);
        }
    }

    /// Record objects that meet in a slot share one machine record, unless a variant can hold each.
    fn record_arms(&self, union: Ty) -> Vec<Ty> {
        let mut arms = self.types.alternatives(union).to_vec();
        arms.retain(|arm| arm.absence().is_none());
        let records: Option<Vec<_>> = (arms.iter())
            .map(|&arm| {
                self.types.object_of(arm)?;
                self.types.closed_record(arm)
            })
            .collect();
        let capture_free = &self.index.capture_free_templates;
        let shared = records.is_some_and(|records| {
            records.len() > 1
                && self.types.result_payloads(&records, capture_free).is_none()
                && (arms.iter().any(|&arm| self.types.keeps_record(arm))
                    || !(records.iter())
                        .all(|&arm| self.types.variant_case(arm, capture_free).is_some()))
        });
        if shared { arms } else { Vec::new() }
    }

    /// Whether `slot` holds `object` without a record between.
    fn nests(&self, slot: Ty, object: Ty) -> bool {
        let mut seen = BitSet::default();
        let mut pending = vec![slot];
        while let Some(ty) = pending.pop() {
            for &arm in self.types.alternatives(ty) {
                if arm == object {
                    return true;
                }
                if !self.types.has_record(arm) && seen.insert(arm.index()) {
                    pending.extend(self.types.children(self.types.kind(arm)));
                }
            }
        }
        false
    }

    /// Choose the machine layouts at the fixed point. Returns whether a slot changed.
    pub(super) fn choose_formats(&mut self) -> bool {
        for object in self.types.objects() {
            self.box_slots(object);
            if self.types.has_record(object) {
                continue;
            }
            self.map_object(object, |solver, slot| {
                if solver.nests(slot, object) {
                    solver.make_dynamic(slot);
                    Ty::DYNAMIC
                } else {
                    slot
                }
            });
        }
        self.share_records();
        self.sync();
        !self.facts.pending.is_empty()
    }

    /// Choose the machine record of the objects that meet in one slot. A field has one slot in
    /// it, whichever objects have the field.
    fn share_records(&mut self) {
        let mut groups = pliron::utils::union_find::UnionFind::default();
        let mut pending = Vec::new();
        for union in self.types.unions() {
            let arms = self.record_arms(union);
            for pair in arms.windows(2) {
                groups.union(pair[0], pair[1]);
            }
            pending.extend(arms);
        }
        let mut shared = BitSet::default();
        for arm in pending {
            if shared.contains(arm.index()) {
                continue;
            }
            let arms = groups.set_members(arm).to_vec();
            let records: Vec<_> = (arms.iter())
                .filter_map(|&arm| self.types.closed_record(arm))
                .collect();
            let mut slots = records[0];
            for &record in &records[1..] {
                slots = self.types.join_fields(slots, record);
            }
            let mut fields = self.types.object_slice(slots).to_vec();
            for field in &mut fields {
                if arms.iter().any(|&arm| self.grows_field(arm, field.name)) {
                    field.ty = self.types.grow(field.ty, Ty::DYNAMIC);
                }
                self.share_slot(field.ty);
            }
            let slots = self.types.intern_properties(&fields);
            for arm in arms {
                shared.insert(arm.index());
                if self.types.carrier(arm) != Some(slots) {
                    self.types.carry(arm, slots);
                    if self.heap.may_redefine(self.types.canonical(arm)) {
                        self.facts.mark(Fact::Object(arm));
                    }
                }
            }
        }
    }

    /// Whether a write adds a field that the record of the object lacks.
    fn grows_field(&self, object: Ty, name: crate::engine::types::NameId) -> bool {
        let lacks =
            |record| (self.types.object_slice(record).iter()).all(|field| field.name != name);
        self.types.closed_record(object).is_some_and(lacks)
            && self.heap.may_add(
                self.types,
                self.types.canonical(object),
                Property::Field(name),
            )
    }

    pub(super) fn write_field(
        &mut self,
        object: Ty,
        property: Option<&str>,
        value: Ty,
    ) -> Option<Ty> {
        let name = property.map(|name| self.types.intern_name(name));
        let mut stored = None;
        for arm in self.types.alternatives(object).to_vec() {
            let Some(layout) = self.types.layout(arm) else {
                continue;
            };
            for position in 0..self.types.children(layout).count() {
                let written = match layout {
                    Layout::Tuple(_) => {
                        property.and_then(|name| name.parse().ok()) == Some(position)
                    }
                    _ => self.types.writes(arm, name, position),
                };
                if written && let Some(slot) = self.write_slot(arm, position, value) {
                    stored = Some(self.types.join(stored.unwrap_or(Ty::BOTTOM), slot));
                }
            }
        }
        stored
    }

    pub(super) fn write_slot(&mut self, object: Ty, position: usize, value: Ty) -> Option<Ty> {
        self.types.object_of(object)?;
        let layout = self.types.layout(object)?;
        let slot = self.types.children(layout).nth(position)?;
        let annotation = self.types.annotation(object);
        let declared = match (self.types.layout(annotation), layout) {
            _ if annotation == Ty::OPEN => Ty::OPEN,
            (Some(Layout::Collection { slots, .. }), Layout::Collection { .. }) => {
                self.types.ty_slice(slots)[position]
            }
            (Some(Layout::Instance { fields, .. }), _) => {
                self.types.object_slice(fields)[position].ty
            }
            _ => slot,
        };
        self.annotate_lists(declared, value);
        let stored = match layout {
            Layout::Instance { .. } if value == Ty::DYNAMIC => value,
            _ => self.slot_layout((declared, slot), value),
        };
        let mut slots = 0..;
        self.map_object(object, |_, slot| {
            if slots.next() == Some(position) {
                stored
            } else {
                slot
            }
        });
        self.types.children(self.types.kind(object)).nth(position)
    }

    pub(super) fn push_element(&mut self, receiver: Ty, value: Ty) -> bool {
        let mut pushed = false;
        for arm in self.types.alternatives(receiver).to_vec() {
            let Some(slot) = self.types.element_slot(arm) else {
                continue;
            };
            pushed = true;
            if value == Ty::BOTTOM {
                continue;
            }
            let item = if self.types.is_partial(value) {
                Ty::OPEN
            } else {
                let value = self.realize(slot, value);
                (self.types).normalize_for_storage(value)
            };
            self.types.store(arm, Layout::Array(item));
        }
        pushed
    }

    /// Let the collection hold what the slots of its iterator hold.
    pub(super) fn share_slots(&mut self, collection: Ty, iterator: Ty) {
        let slots: Vec<_> = self.types.children(self.types.kind(iterator)).collect();
        for arm in self.types.alternatives(collection).to_vec() {
            if self.types.object_of(arm).is_some() {
                let mut slots = slots.iter().copied();
                self.map_object(arm, |_, slot| slots.next().unwrap_or(slot));
            }
        }
    }

    pub(super) fn iterable_record(&self, kind: TyKind) -> Option<IterableRecord> {
        match kind {
            TyKind::Layout(Layout::Collection { class, .. }) => class.record(),
            _ => None,
        }
    }

    pub(super) fn collection_kind(&self, ty: Ty) -> Option<crate::source::CollectionKind> {
        self.types
            .common(ty, |kind| match self.iterable_record(kind)? {
                IterableRecord::Collection(collection) => Some(collection),
                IterableRecord::Iterator(_) => None,
            })
    }

    pub(super) fn array_annotation(&mut self, declared: Ty) -> bool {
        let present = self.types.strip_nullish(declared).0;
        let kind = self.types.kind(present);
        kind.is_array() || matches!(kind, TyKind::Layout(Layout::Tuple(_)))
    }

    /// Whether the annotation of a slot fixes its layout. A primitive and a native object have
    /// one layout in the whole program. Every other object fixes its own.
    pub(super) fn fixes_slot(&mut self, ty: Ty) -> bool {
        if !self.types.fixes_layout(ty) || self.types.is_vacant(ty) {
            return false;
        }
        self.types.integer_domain(ty).is_some()
            || self.types.alternatives(ty).iter().all(|&member| {
                !self.types.may_reference(member) || self.types.kind(member).native().is_some()
            })
    }

    /// The type of a slot declared as `declared` that receives `value`. A value keeps its objects.
    pub(super) fn stored_layout(&mut self, declared: Ty, value: Ty) -> Ty {
        if value == Ty::DYNAMIC && self.types.kind(declared).dynamic_view().is_some() {
            return declared;
        }
        if self.types.is_open(declared) {
            return value;
        }
        let integers = matches!(self.types.layout(declared), Some(Layout::Array(item)) if self.holds_integers(item));
        let domain = self.types.integer_domain(declared);
        if integers || domain.is_some_and(|domain| value == Ty::integer_value(domain)) {
            return declared;
        }
        if self.fixes_slot(declared) {
            let base = (self.types).normalize_for_storage(declared);
            if self.types.join(base, value) == base {
                return declared;
            }
            return placed(self.types, declared, value);
        }
        value
    }

    fn slot_layout(&mut self, (declared, stored): (Ty, Ty), value: Ty) -> Ty {
        let value = self.stored_layout(declared, value);
        let value = self.realize(stored, value);
        let joined = self.types.join(stored, value);
        self.share_slot(joined);
        joined
    }

    pub(super) fn capture_key(&mut self, owner: CaptureOwner) -> CaptureOwner {
        self.described_owner(owner, &mut Outer::default())
    }

    pub(super) fn argument_key(&mut self, inputs: Ty) -> ArgumentKey {
        ArgumentKey(self.described(inputs, &mut Outer::default()))
    }

    /// A key that also names every object by its structure to which nothing was written.
    pub(super) fn shared_key(&mut self, inputs: Ty) -> ArgumentKey {
        let mut outer = Outer {
            shares_empty: true,
            ..Outer::default()
        };
        ArgumentKey(self.described(inputs, &mut outer))
    }

    fn described_owner(&mut self, owner: CaptureOwner, outer: &mut Outer) -> CaptureOwner {
        match owner {
            CaptureOwner::Template(template, Some(Receiver::Object(ty))) => {
                let receiver = Receiver::Object(self.described(ty, outer));
                CaptureOwner::Template(template, Some(receiver))
            }
            _ => owner,
        }
    }

    /// The structure of `ty` without its locations. The one object of a declaration keeps its
    /// own, and so does an object that nothing was written to.
    fn described(&mut self, ty: Ty, outer: &mut Outer) -> Ty {
        let ty = self.types.canonical(ty);
        if let Some(callee) = self.types.callee(ty) {
            let Callee::Body(identity) = callee else {
                return ty;
            };
            let capture_owner = self.described_owner(identity.capture_owner, outer);
            return self.types.func(FuncIdentity {
                capture_owner,
                ..identity
            });
        }
        match self.types.form(ty) {
            TyKind::Caught(reason) => {
                let reason = self.described(reason, outer);
                self.types.caught_value(reason)
            }
            TyKind::At(_) if self.types.is_shared(ty) => ty,
            TyKind::At(_) if outer.objects.contains(&ty) => {
                outer.met_cycle = true;
                Ty::OPEN
            }
            TyKind::At(_) => {
                if let Some(&description) = outer.acyclic.get(&ty) {
                    return description;
                }
                let Some(layout) = self.types.layout(ty) else {
                    return Ty::BOTTOM;
                };
                if !outer.shares_empty && self.types.children(layout).any(|slot| slot == Ty::BOTTOM)
                {
                    return ty;
                }
                let met_before = std::mem::replace(&mut outer.met_cycle, false);
                outer.objects.push(ty);
                let layout = self.map_layout(layout, |solver, slot| solver.described(slot, outer));
                outer.objects.pop();
                let description = self.types.describe(layout);
                if !outer.met_cycle {
                    outer.acyclic.insert(ty, description);
                }
                outer.met_cycle |= met_before;
                description
            }
            _ => self.map_children(ty, |solver, slot| solver.described(slot, outer)),
        }
    }

    pub(super) fn closed_object(
        &mut self,
        reader: InstanceId,
        expr: &'h Expr,
        props: Vec<ObjectProp>,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        let written = self.types.object(&props, None);
        let placed = (self.index.expressions.index(expr))
            .filter(|_| props.is_empty())
            .and_then(|site| self.inst_sites[reader].get(site)?.object);
        let destination = (self.destination(expr, &props, expected))
            .or_else(|| placed.map(|object| (object, object)));
        let dictionary = destination.is_some_and(|(_, object)| {
            matches!(self.types.layout(object), Some(Layout::Dictionary(_)))
        });
        let object = match destination {
            Some((_, object)) => Some(object),
            None if props.is_empty() => None,
            None => Some(self.site_object(reader, expr)?),
        };
        if !dictionary
            && let Some(object) = object
            && self.redefines_field(reader, object, &props)
        {
            for field in props {
                self.make_dynamic(field.ty);
            }
            self.coerce_fields(reader, expr, Ty::DYNAMIC);
            return Ok(Ty::DYNAMIC);
        }
        let (ty, object) = match destination {
            Some((ty, object)) => {
                self.place_at(reader, expr, object);
                for field in props {
                    let name = self.types.name_str(field.name).to_owned();
                    self.write_field(object, Some(&name), field.ty);
                }
                (ty, object)
            }
            None => match self.types.layout(written) {
                Some(layout) if !props.is_empty() && !self.types.is_open(written) => {
                    let object = self.constructed(reader, expr, layout)?;
                    (object, object)
                }
                _ => (written, written),
            },
        };
        self.coerce_fields(reader, expr, object);
        Ok(ty)
    }

    fn coerce_fields(&mut self, reader: InstanceId, expr: &'h Expr, object: Ty) {
        let fields = self.index.expressions.object_fields(expr);
        for (i, (name, value)) in fields.into_iter().flatten().enumerate() {
            let slot = match self.types.layout(object) {
                Some(Layout::Record(props)) => {
                    let field = self.types.named_field(props, i, name);
                    field.map(|(_, field)| field.ty)
                }
                Some(Layout::Dictionary(item)) => Some(item),
                _ => Some(object),
            };
            if let Some(slot) = slot {
                self.record_coercion(reader, self.operand(value), slot);
            }
        }
    }

    /// Whether a descriptor can reach a field that the new object is written or stored with.
    fn redefines_field(&mut self, reader: InstanceId, object: Ty, written: &[ObjectProp]) -> bool {
        let object = self.types.canonical(object);
        let stored = (self.types.carrier(object)).or_else(|| self.types.closed_record(object));
        let stored =
            stored.map_or_else(Vec::new, |fields| self.types.object_slice(fields).to_vec());
        (written.iter().chain(&stored)).any(|field| {
            let field = Property::Field(field.name);
            self.changed(reader, object, Probe::Descriptor(field))
        })
    }
}
