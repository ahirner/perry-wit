use super::*;

use perry_mir::iteration::IterableRecord;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(pub(super) Ty);

#[derive(Default)]
struct Outer {
    objects: Vec<Ty>,
    shares_empty: bool,
    acyclic: HashMap<Ty, Ty>,
    met_cycle: bool,
}

impl<'h> Solver<'h, '_> {
    pub(super) fn map_object(&mut self, object: Ty, map: impl FnMut(&mut Self, Ty) -> Ty) -> bool {
        let Some(layout) = self.types.layout(object) else {
            return false;
        };
        let mapped = TypeTable::map_layout(self, layout, map);
        if mapped != layout {
            self.types.store(object, mapped);
        }
        mapped != layout
    }

    pub(super) fn realize(&mut self, current: Ty, ty: Ty) -> Ty {
        self.realize_at(current, ty, None)
    }

    fn realize_at(&mut self, current: Ty, ty: Ty, expr: Option<&Expr>) -> Ty {
        let outer = self.types.enter_write(true);
        let parsed = expr.is_some_and(hir_compat::parses_json);
        let realized = self.realize_within(current, ty, &mut Vec::new(), parsed);
        self.types.enter_write(outer);
        realized
    }

    pub(super) fn storage_layout(&mut self, ty: Ty, layout: Layout) -> Layout {
        match layout {
            Layout::Sequence(..) => Layout::Array(self.types.element(ty)),
            other => other,
        }
    }

    fn realize_within(
        &mut self,
        current: Ty,
        ty: Ty,
        within: &mut Vec<(Ty, Ty)>,
        parsed: bool,
    ) -> Ty {
        let layout = match self.types.form(ty) {
            TyKind::Union(_) => {
                let mut arms = self.types.alternatives(ty).to_vec();
                for arm in &mut arms {
                    *arm = self.realize_within(current, *arm, within, parsed);
                }
                if arms == self.types.alternatives(ty) {
                    return self.types.canonical(ty);
                }
                return self.types.union(&arms);
            }
            TyKind::JsonLiteral(name) => {
                return self.types.literal(self.ctx, name.get(self.ctx).as_str());
            }
            TyKind::JsonChoice(span) => {
                if !self
                    .types
                    .ty_slice(span)
                    .iter()
                    .all(|&arm| self.types.kind(arm).lists())
                {
                    return Ty::DYNAMIC;
                }
                let mut slots = self.types.ty_slice(span).to_vec();
                for ty in &mut slots {
                    *ty = self.types.element(*ty);
                }
                let item = self.types.union(&slots);
                let item = if self.types.scalar_or_absent(item) {
                    item
                } else {
                    Ty::DYNAMIC
                };
                let layout = self.types.array(item);
                return self.realize_within(current, layout, within, parsed);
            }
            TyKind::At(_) if parsed && let Some(layout) = self.types.layout(ty) => layout,
            TyKind::Layout(Layout::Function(_)) => return Ty::BOTTOM,
            TyKind::Layout(layout) if !self.types.is_partial(ty) => layout,
            _ => return ty,
        };
        let layout = self.storage_layout(ty, layout);
        match layout {
            Layout::Record(_) if parsed => {}
            Layout::Record(_) | Layout::Dictionary(_) => {
                if let Some(object) = self.types.declared(ty) {
                    return object;
                }
                let object = self.types.allocate(None, Ty::OPEN);
                self.types.share(object);
                self.declare_layout(object, ty);
                return self.types.canonical(object);
            }
            Layout::Array(item) if self.holds_integers(item) => return ty,
            Layout::Collection { class, .. } if class.record().is_none() => return ty,
            Layout::Function(_) | Layout::Instance { .. } => return ty,
            Layout::Array(_)
            | Layout::Tuple(_)
            | Layout::Sequence(..)
            | Layout::Promise(..)
            | Layout::Collection { .. } => {}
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
        let layout = TypeTable::map_slots(self, layout, held, |solver, slot, held| {
            solver.realize_within(held.unwrap_or(Ty::BOTTOM), slot, within, parsed)
        });
        within.pop();
        self.types.store(object, layout);
        object
    }

    fn holds_integers(&self, ty: Ty) -> bool {
        (self.types.integer_domain(ty)).is_some()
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
        let current = (self.inst_sites[inst].get(&site)).and_then(|entry| entry.object);
        let object = self.realize_at(current.unwrap_or(Ty::BOTTOM), ty, Some(expr));
        if object != ty {
            self.inst_sites[inst].entry(site).or_default().object = Some(object);
        }
        object
    }

    pub(super) fn place_at(&mut self, inst: InstanceId, expr: &Expr, object: Ty) {
        let Some(site) = self.index.expressions.index(expr) else {
            return;
        };
        let entry = self.inst_sites[inst].entry(site).or_default();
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
            let layout = TypeTable::map_slots(self, layout, held, |solver, slot, held| {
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

    fn record_arms(&self, union: Ty) -> Vec<Ty> {
        let mut arms = self.types.alternatives(union).to_vec();
        arms.retain(|arm| arm.absence().is_none());
        let capture_free = &self.index.capture_free_templates;
        let shared = arms.len() > 1
            && arms.iter().all(|&a| {
                self.types.object_of(a).is_some() && self.types.closed_record(a).is_some()
            })
            && self.types.result_payloads(&arms, capture_free).is_none()
            && (arms.iter().any(|&a| self.types.keeps_record(a))
                || self.types.tagged_cases(&arms, capture_free).is_none());
        if shared { arms } else { Vec::new() }
    }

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
        self.facts.has_readers()
    }

    fn share_records(&mut self) {
        let mut groups = pliron::utils::union_find::UnionFind::default();
        let mut pending = Vec::new();
        for union in self.types.unions() {
            let arms = self.record_arms(union);
            for &[one, next] in arms.array_windows() {
                groups.union(one, next);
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
            let joined =
                (records.into_iter()).reduce(|slots, record| self.types.join_fields(slots, record));
            let Some(slots) = joined else { continue };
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

    fn grows_field(&self, object: Ty, name: crate::engine::types::NameId) -> bool {
        let Some(record) = self.types.closed_record(object) else {
            return false;
        };
        self.types.matching_field(record, 0, name).is_none()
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
            for position in self.types.written_slots(arm, name) {
                if let Some(slot) = self.write_slot(arm, position, value) {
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
            (Some(declared @ Layout::Collection { .. }), Layout::Collection { .. })
            | (Some(declared @ Layout::Instance { .. }), _) => {
                self.types.children(declared).nth(position)?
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

    pub(super) fn share_slots(&mut self, collection: Ty, holder: Ty) {
        let Some(layout) = self.types.layout(holder) else {
            return;
        };
        let slots: Vec<_> = self.types.children(layout).collect();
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

    pub(super) fn fixes_slot(&mut self, ty: Ty) -> bool {
        if !self.types.fixes_layout(ty) || self.types.is_vacant(ty) {
            return false;
        }
        self.types.integer_domain(ty).is_some()
            || self.types.alternatives(ty).iter().all(|&member| {
                !self.types.may_reference(member) || self.types.kind(member).native().is_some()
            })
    }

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
                let layout = TypeTable::map_layout(self, layout, |solver, slot| {
                    solver.described(slot, outer)
                });
                outer.objects.pop();
                let description = self.types.describe(layout);
                if !outer.met_cycle {
                    outer.acyclic.insert(ty, description);
                }
                outer.met_cycle |= met_before;
                description
            }
            _ => TypeTable::map_children(self, ty, |solver, slot| solver.described(slot, outer)),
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
            .and_then(|site| self.inst_sites[reader].get(&site)?.object);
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
