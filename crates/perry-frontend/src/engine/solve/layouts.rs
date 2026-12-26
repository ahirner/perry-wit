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
}

impl<'h> Solver<'h, '_> {
    pub(super) fn structural_annotation(&self, ty: Ty) -> bool {
        use shapes::generics::Declaration;
        !self.holds_integers(ty)
            && self.types.kind(ty).nominal().is_some_and(|(name, _)| {
                matches!(
                    self.decls.declaration(name),
                    Some(Declaration::Alias(_) | Declaration::Interface(_))
                ) || self.decls.foreign_type(self.ctx, name).is_some()
                    || self.decls.unshadowed(name)
                        && shapes::generics::record_utility(name.get(self.ctx))
            })
    }

    pub(super) fn shape_of(&mut self, ty: Ty) -> Ty {
        shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .structure(ty)
            .unwrap_or(ty)
    }

    /// The type of a value that `ty` describes. Its objects are those that `current` names in
    /// the same places, or new ones.
    pub(super) fn realize(&mut self, current: Ty, ty: Ty) -> Ty {
        let outer = self.types.enter_write(true);
        let realized = self.realize_within(current, ty, &mut Vec::new());
        self.types.enter_write(outer);
        realized
    }

    fn realize_within(&mut self, current: Ty, ty: Ty, within: &mut Vec<(Ty, Ty)>) -> Ty {
        let kind = self.types.form(ty);
        match kind {
            TyKind::Union(_) => {
                let mut arms = self.types.alternatives(ty).to_vec();
                for arm in &mut arms {
                    *arm = self.realize_within(current, *arm, within);
                }
                return self.types.union(&arms);
            }
            TyKind::Signature { .. } => return Ty::BOTTOM,
            TyKind::At(_) => return ty,
            _ if self.types.is_partial(ty) => return ty,
            _ => {}
        }
        if let Some(object) = self.declared_object(ty) {
            return object;
        }
        if self.structural_annotation(ty) {
            let shape = self.shape_of(ty);
            return match self.types.kind(shape) {
                TyKind::Variant(_) => ty,
                _ if shape == ty => ty,
                _ => self.realize_within(current, shape, within),
            };
        }
        let list = matches!(kind, TyKind::Array(item) if !self.holds_integers(item));
        let owns_layout = list
            || matches!(kind, TyKind::Tuple(_) | TyKind::Promise(..))
            || self.iterable_record(kind).is_some();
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
        let object = peer.unwrap_or_else(|| self.types.allocate(TyKind::Bottom, ty));
        self.types.annotate(object, ty);
        within.push((ty, object));
        let layout = self.map_slots(ty, self.types.kind(object), |solver, slot, held| {
            solver.realize_within(held.unwrap_or(Ty::BOTTOM), slot, within)
        });
        within.pop();
        self.types.store(object, self.types.form(layout));
        object
    }

    fn holds_integers(&self, ty: Ty) -> bool {
        (self.types.integer_domain(self.ctx, self.decls, ty)).is_some()
    }

    pub(super) fn declared_object(&mut self, ty: Ty) -> Option<Ty> {
        if self.types.object_of(ty).is_some() {
            return matches!(self.types.kind(ty), TyKind::Object { .. }).then_some(ty);
        }
        if let Some(object) = self.types.declared(ty) {
            return Some(object);
        }
        let shape = if self.structural_annotation(ty) {
            self.shape_of(ty)
        } else {
            ty
        };
        let TyKind::Object { props, index } = self.types.form(shape) else {
            return None;
        };
        if self.types.is_partial(ty)
            || index.is_some() && !self.types.object_slice(props).is_empty()
        {
            return None;
        }
        let known = self.types.declared(shape);
        let object = known.unwrap_or_else(|| {
            let object = self.types.allocate(TyKind::Bottom, ty);
            self.types.share(object);
            object
        });
        for described in [ty, shape] {
            self.types.declare(described, object);
        }
        if known.is_none() {
            let layout = self.map_children(shape, |solver, slot| solver.realize(Ty::BOTTOM, slot));
            self.types.store(object, self.types.form(layout));
        }
        Some(object)
    }

    pub(super) fn declared_entry(&mut self, ty: Ty) -> Option<Ty> {
        let declared = self.declared_type(ty);
        let shape = self.shape_of(declared);
        match self.types.kind(shape) {
            TyKind::Object { props, index } if self.types.object_slice(props).is_empty() => index,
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
        layout: TyKind,
    ) -> Result<Ty> {
        let entry = self.site_mut(inst, expr)?;
        let object = match entry.object {
            Some(object) => object,
            None => {
                let object = self.types.allocate(TyKind::Bottom, Ty::OPEN);
                self.site_mut(inst, expr)?.object = Some(object);
                object
            }
        };
        self.types.store(object, layout);
        Ok(self.types.canonical(object))
    }

    /// The array that the expression creates. It also holds what code writes into it later.
    pub(super) fn created_array(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        element: Ty,
    ) -> Result<Ty> {
        if self.array_reconfigured(inst, expr) {
            return Ok(self.array_object(inst, expr));
        }
        let array = self.constructed(inst, expr, TyKind::Array(Ty::BOTTOM))?;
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
        let object = self.constructed(inst, expr, TyKind::Bottom)?;
        self.types.annotate(object, declared);
        let layout = self.map_slots(declared, self.types.kind(object), |solver, slot, held| {
            let held = held.unwrap_or(Ty::BOTTOM);
            if slot == Ty::DYNAMIC {
                held
            } else {
                solver.realize(held, slot)
            }
        });
        self.types.store(object, self.types.form(layout));
        Ok(self.types.canonical(object))
    }

    pub(super) fn store_entry(&mut self, collection: Ty, values: &[Ty]) {
        for (position, &value) in values.iter().enumerate() {
            self.write_slot(collection, position, value);
        }
    }

    pub(super) fn annotate_lists(&mut self, declared: Ty, value: Ty) {
        let [declared, value] = [declared, value].map(|ty| self.types.strip_nullish(ty).0);
        if let TyKind::Array(item) = self.types.kind(declared)
            && let TyKind::Array(slot) = self.types.kind(value)
            && self.types.object_of(value).is_some()
            && self.types.annotation(value) == Ty::OPEN
        {
            self.types.annotate(value, declared);
            self.annotate_lists(item, slot);
        }
    }

    /// Record objects that meet in a slot share one machine record, unless each is a variant.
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
                && !(records.iter())
                    .all(|&arm| self.types.variant_case(arm, capture_free).is_some())
        });
        if shared { arms } else { Vec::new() }
    }

    /// Whether `slot` holds `object` without a record between, which alone has a recursive
    /// machine layout.
    fn nests(&self, slot: Ty, object: Ty) -> bool {
        let mut seen = BitSet::default();
        let mut pending = vec![slot];
        while let Some(ty) = pending.pop() {
            for &arm in self.types.alternatives(ty) {
                if arm == object {
                    return true;
                }
                if self.types.closed_record(arm).is_none() && seen.insert(arm.index()) {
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
            if self.types.closed_record(object).is_some() {
                continue;
            }
            let layout = self.types.layout(object);
            let boxed = self.map_children(layout, |solver, slot| {
                if solver.nests(slot, object) {
                    solver.make_dynamic(slot);
                    Ty::DYNAMIC
                } else {
                    slot
                }
            });
            if boxed != layout {
                self.types.store(object, self.types.form(boxed));
            }
        }
        self.types.link_equal();
        self.share_records();
        self.sync();
        self.reconfigure_shared();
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
            let mut slots = self.types.object_slice(slots).to_vec();
            for slot in &mut slots {
                slot.ty = self.shared_slot(slot.ty);
            }
            let carrier = self.types.intern_properties(&slots);
            for (arm, record) in arms.into_iter().zip(records) {
                shared.insert(arm.index());
                self.types.carry(arm, carrier);
                let stored = self.types.as_stored(record, &slots);
                if stored != record {
                    let layout = self.types.record_type(stored);
                    self.types.store(arm, self.types.form(layout));
                }
            }
        }
    }

    pub(super) fn write_field(
        &mut self,
        object: Ty,
        property: Option<&str>,
        value: Ty,
    ) -> Option<Ty> {
        let mut stored = None;
        for arm in self.types.alternatives(object).to_vec() {
            let position = match self.types.kind(arm) {
                TyKind::Tuple(_) => property.and_then(|name| name.parse().ok()),
                TyKind::Object { props, index } if self.types.object_slice(props).is_empty() => {
                    index.map(|_| 0)
                }
                TyKind::Object { props, index: None } => property.and_then(|name| {
                    self.types
                        .named_field(props, 0, name)
                        .map(|(position, _)| position)
                }),
                _ => None,
            };
            if let Some(position) = position
                && let Some(slot) = self.write_slot(arm, position, value)
            {
                stored = Some(self.types.join(stored.unwrap_or(Ty::BOTTOM), slot));
            }
        }
        stored
    }

    fn write_slot(&mut self, object: Ty, position: usize, value: Ty) -> Option<Ty> {
        self.types.object_of(object)?;
        let slot = self.types.children(self.types.kind(object)).nth(position)?;
        let annotation = self.types.form(self.types.annotation(object));
        let declared = match (annotation, self.types.kind(object)) {
            (TyKind::Open, _) => Ty::OPEN,
            (TyKind::Generic { args, .. }, TyKind::Generic { .. }) => {
                self.types.ty_slice(args)[position]
            }
            _ => slot,
        };
        self.annotate_lists(declared, value);
        let stored = self.slot_layout((declared, slot), value);
        let mut slots = 0..;
        let layout = self.types.layout(object);
        let layout = self.types.map_children(layout, |_, slot| {
            if slots.next() == Some(position) {
                stored
            } else {
                slot
            }
        });
        self.types.store(object, self.types.form(layout));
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
                (self.types).normalize_for_storage(self.ctx, self.decls, value)
            };
            self.types.store(arm, TyKind::Array(item));
        }
        pushed
    }

    /// Let the collection hold what the slots of its iterator hold.
    pub(super) fn share_slots(&mut self, collection: Ty, iterator: Ty) {
        let slots: Vec<_> = self.types.children(self.types.kind(iterator)).collect();
        for arm in self.types.alternatives(collection).to_vec() {
            if self.types.object_of(arm).is_some() {
                let mut slots = slots.iter().copied();
                let layout = self.types.layout(arm);
                let layout =
                    (self.types).map_children(layout, |_, slot| slots.next().unwrap_or(slot));
                self.types.store(arm, self.types.form(layout));
            }
        }
    }

    pub(super) fn iterable_record(&self, kind: TyKind) -> Option<IterableRecord> {
        let (name, _) = kind.nominal()?;
        if !self.decls.unshadowed(name) {
            return None;
        }
        IterableRecord::from_type_name(name.get(self.ctx))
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
        kind.is_array() || matches!(kind, TyKind::Tuple(_))
    }

    pub(super) fn needs_array_properties(
        &mut self,
        reader: InstanceId,
        declared: Ty,
        origin: Provenance,
    ) -> bool {
        self.array_annotation(declared) && self.facts.property_array(reader, origin)
    }

    /// Whether the annotation of a slot fixes its layout. A primitive and a native object have
    /// one layout in the whole program. Every other object fixes its own.
    pub(super) fn fixes_slot(&mut self, ty: Ty) -> bool {
        if !self.types.fixes_layout(ty) {
            return false;
        }
        let shape = self.shape_of(ty);
        self.types
            .integer_domain(self.ctx, self.decls, ty)
            .is_some()
            || self.types.alternatives(shape).iter().all(|&member| {
                !self.types.may_reference(member)
                    || builtins::native_kind(self.ctx, self.decls, self.types.kind(member))
                        .is_some()
            })
    }

    /// The type of a slot declared as `declared` that receives `value`. A value keeps its objects.
    pub(super) fn stored_layout(&mut self, declared: Ty, value: Ty) -> Ty {
        if value == Ty::DYNAMIC
            && builtins::dynamic_view(self.ctx, self.decls, self.types, declared)
        {
            return declared;
        }
        if self.types.is_open(declared) {
            return value;
        }
        let integers =
            matches!(self.types.kind(declared), TyKind::Array(item) if self.holds_integers(item));
        let domain = self.types.integer_domain(self.ctx, self.decls, declared);
        if integers || domain.is_some_and(|domain| value == Ty::integer_value(domain)) {
            return declared;
        }
        if self.fixes_slot(declared) {
            let shape = self.shape_of(declared);
            let base = (self.types).normalize_for_storage(self.ctx, self.decls, shape);
            if self.types.covers_alternatives(base, value) {
                return shape;
            }
            return placed(self.types, shape, value);
        }
        value
    }

    fn slot_layout(&mut self, (declared, stored): (Ty, Ty), value: Ty) -> Ty {
        let value = self.stored_layout(declared, value);
        let value = self.realize(stored, value);
        let joined = self.types.join(stored, value);
        self.shared_slot(joined)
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
        match self.types.form(ty) {
            TyKind::Func(identity) => {
                let capture_owner = self.described_owner(identity.capture_owner, outer);
                self.types.func(FuncIdentity {
                    capture_owner,
                    ..identity
                })
            }
            TyKind::Caught(reason) => {
                let reason = self.described(reason, outer);
                self.types.caught_value(reason)
            }
            TyKind::At(_) if self.types.is_shared(ty) => ty,
            TyKind::At(_) if outer.objects.contains(&ty) => Ty::OPEN,
            TyKind::At(_) => {
                let layout = self.types.layout(ty);
                let slots = self.types.form(layout);
                if !outer.shares_empty && self.types.children(slots).any(|slot| slot == Ty::BOTTOM)
                {
                    return ty;
                }
                outer.objects.push(ty);
                let layout =
                    self.map_children(layout, |solver, slot| solver.described(slot, outer));
                outer.objects.pop();
                layout
            }
            _ => self.map_children(ty, |solver, slot| solver.described(slot, outer)),
        }
    }
}
