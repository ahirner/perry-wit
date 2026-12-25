//! Signature shapes and structural constraints for mutable storage.
use super::*;
use crate::engine::types::{ChildPairs, PropertiesId, TypeContext};
use perry_mir::iteration::IterableRecord;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(pub(super) Ty);

#[derive(Clone, Copy)]
enum Input {
    Key,
    Formal,
}

impl TypeTable {
    pub(super) fn storage_pairs(&self, left: TyKind, right: TyKind) -> Option<ChildPairs> {
        match (left, right) {
            (TyKind::Tuple(_), _) => self.paired_tuples(left, right),
            (TyKind::Object { index: a, .. }, TyKind::Object { index: b, .. })
                if a.is_some() != b.is_some() =>
            {
                None
            }
            (TyKind::Signature { .. }, _) => None,
            _ => ChildPairs::new(left, right),
        }
    }
}

impl Solver<'_, '_> {
    /// Tracked mutable storage for a typed array literal so aliases through tuples, locals, and
    /// generic helpers share widening writes while keeping the array's syntactic `TyKind::Array`.
    pub(super) fn tracked_array_storage(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        element: Ty,
    ) -> Result<Ty> {
        let (_, loc, _) = self.storage_site(inst, expr, CellKind::Array)?;
        let array = self.types.tracked_array_ty(element, loc);
        self.site_mut(inst, expr)?.resolution = Some(SiteResolution::TypedArray(array));
        self.write_cell(loc, element);
        Ok(array)
    }

    pub(super) fn join_values(&mut self, a: Ty, b: Ty) -> Ty {
        let joined = self.types.join_bounded(a, b);
        self.facts.join_layouts(self.types, joined)
    }

    pub(super) fn structural_annotation(&self, ty: Ty) -> bool {
        use shapes::generics::Declaration;
        self.types.kind(ty).nominal().is_some_and(|(name, _)| {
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

    pub(super) fn structural_record(&mut self, ty: Ty) -> Option<PropertiesId> {
        if self.structural_annotation(ty) {
            shapes::generics::Resolver::new(self.ctx, self.decls, self.types).record(ty, 0)
        } else {
            self.types.closed_record(ty)
        }
    }

    pub(super) fn located(&mut self, reader: InstanceId, expr: &Expr, ty: Ty, stored: Ty) -> Ty {
        let Some(loc) = self.creation_location(reader, expr, None) else {
            return ty;
        };
        let [ty, stored] = [ty, stored]
            .map(|object| self.map_children(object, |solver, slot| solver.unnested(loc, slot)));
        self.facts.write_object(self.types, loc, stored);
        self.types.array_at(ty, loc)
    }

    pub(super) fn creation_location(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        declared: Option<LocId>,
    ) -> Option<LocId> {
        let index = self.index.expressions.index(expr)?;
        let site = self.inst_sites[reader].entry(index, SiteEntry::default);
        let loc = *site
            .layout
            .get_or_insert_with(|| declared.unwrap_or_else(|| self.facts.alloc_record(Ty::BOTTOM)));
        if let Some(declared) = declared {
            self.facts.merge_layouts(self.types, loc, declared);
        }
        Some(loc)
    }

    pub(super) fn entry_layout(&mut self, base: shapes::TypeName, declared: &[Ty]) -> Ty {
        let entry: Vec<Ty> = (declared.iter())
            .map(|&slot| {
                if self.fixes_slot(slot) {
                    slot
                } else {
                    Ty::NEVER
                }
            })
            .collect();
        self.types.generic(base, &entry)
    }

    pub(super) fn store_entry(&mut self, reader: InstanceId, receiver: Ty, values: &[Ty]) {
        let (Some(loc), TyKind::Generic { base, args }) = (
            self.types.record_layout(receiver),
            self.types.kind(receiver),
        ) else {
            return;
        };
        let declared = self.types.ty_slice(args).to_vec();
        let layout = self.facts.read_storage(reader, loc).1;
        let layout: Vec<Ty> = self.types.children(self.types.kind(layout)).collect();
        let mut entry = Vec::with_capacity(layout.len());
        for ((declared, layout), &value) in declared.into_iter().zip(layout).zip(values) {
            entry.push(self.contained(reader, loc, (declared, layout), value));
        }
        let entry = self.types.generic(base, &entry);
        self.facts.write(self.types, loc, entry);
    }

    pub(super) fn declared_location(&mut self, ty: Ty, props: PropertiesId) -> LocId {
        let record = self.types.record_type(props);
        self.shared_location([ty, record], Facts::alloc_record, |solver| {
            let mut fields = solver.types.object_slice(props).to_vec();
            for field in &mut fields {
                field.ty = solver.declaration_layout(field.ty);
            }
            solver.types.object(&fields, None)
        })
    }

    fn shared_location(
        &mut self,
        names: [Ty; 2],
        alloc: fn(&mut Facts, Ty) -> LocId,
        layout: impl FnOnce(&mut Self) -> Ty,
    ) -> LocId {
        let known = (names.iter()).find_map(|&ty| self.facts.records.get(ty).copied().flatten());
        let loc = known.unwrap_or_else(|| alloc(&mut self.facts, Ty::BOTTOM));
        for ty in names {
            *self.facts.records.slot(ty) = Some(loc);
        }
        if known.is_none() {
            self.facts.annotate(loc, names[0]);
            let layout = layout(self);
            self.facts.write(self.types, loc, layout);
        }
        loc
    }

    /// The type that a value written to `slot` of the object at `loc` has to fit.
    fn annotated_slot(&mut self, loc: LocId, slot: Ty) -> Ty {
        match self.facts.annotation(loc) {
            Ty::OPEN => Ty::OPEN,
            _ => slot,
        }
    }

    pub(super) fn annotate_lists(&mut self, declared: Ty, value: Ty) {
        let [declared, value] = [declared, value].map(|ty| self.types.strip_nullish(ty).0);
        if let TyKind::Array(item) = self.types.kind(declared)
            && let Some(loc) = self.types.array_storage_loc(value)
        {
            self.facts.annotate(loc, item);
            self.annotate_lists(item, self.facts[loc]);
        }
    }

    pub(super) fn entry_location(&mut self, ty: Ty) -> Option<(Ty, LocId)> {
        let shape = self.shape_of(ty);
        let TyKind::Object { props, index } = self.types.kind(shape) else {
            return None;
        };
        let entry = index.filter(|_| self.types.object_slice(props).is_empty())?;
        let loc = self.shared_location([ty, shape], Facts::alloc, |solver| {
            solver.declaration_layout(entry)
        });
        Some((entry, loc))
    }

    /// The record of each arm of a union and the record that stores it, unless each arm is a
    /// variant.
    fn union_records(&mut self, union: Ty) -> Vec<(PropertiesId, PropertiesId)> {
        let mut arms = self.flattened(union);
        arms.retain(|arm| arm.absence().is_none());
        let mut records = Vec::with_capacity(arms.len());
        let mut stored = Vec::with_capacity(arms.len());
        for arm in arms {
            let Some(record) =
                shapes::generics::Resolver::new(self.ctx, self.decls, self.types).record(arm, 0)
            else {
                return Vec::new();
            };
            let declared = self.types.record_type(record);
            let Some(loc) = (self.types.object_layout(arm))
                .or_else(|| self.facts.object_location(self.types, declared))
            else {
                return Vec::new();
            };
            let layout = self.types.closed_record(self.facts.resolve(loc).1);
            records.push(record);
            stored.push((record, layout.unwrap_or(record)));
        }
        let capture_free = &self.index.capture_free_templates;
        if records.len() < 2
            || self.types.result_payloads(&records, capture_free).is_some()
            || (records.iter()).all(|&arm| self.types.variant_case(arm, capture_free).is_some())
        {
            return Vec::new();
        }
        stored
    }

    /// The arms of a union share one record. A field has one slot in it, whichever arms have it.
    pub(super) fn share_records(&mut self, reader: InstanceId) -> bool {
        let mut groups = pliron::utils::union_find::UnionFind::default();
        let mut firsts = Vec::new();
        let mut stored = Vec::new();
        for union in self.types.unions().to_vec() {
            let arms = self.union_records(union);
            let Some((&(_, first), rest)) = arms.split_first() else {
                continue;
            };
            for &(_, arm) in rest {
                groups.union(first, arm);
            }
            firsts.push(first);
            stored.extend(arms);
        }
        self.shared_records = IdxVec::default();
        for first in firsts {
            if self.shared_record(first).is_some() {
                continue;
            }
            let arms = groups.set_members(first);
            let mut slots = self.types.shared_slots(arms);
            for slot in &mut slots {
                slot.ty = self.shared_slot(reader, slot.ty);
                if matches!(self.types.kind(slot.ty), TyKind::Union(_))
                    && self.boxed_members(slot.ty)
                {
                    slot.ty = Ty::DYNAMIC;
                }
            }
            let shared = self.types.intern_properties(&slots);
            for &arm in arms {
                *self.shared_records.slot(arm) = Some(shared);
            }
        }
        for (record, layout) in stored {
            *self.shared_records.slot(record) = self.shared_record(layout);
        }
        let mut changed = false;
        for loc in self.facts.object_roots() {
            let Some(record) = self.types.closed_record(self.facts.resolve(loc).1) else {
                continue;
            };
            let Some(shared) = self.shared_record(record) else {
                continue;
            };
            let slots = self.types.object_slice(shared).to_vec();
            let stored = self.types.as_stored(record, &slots);
            if stored != record {
                let mut fields = ChildPairs::fields(record, stored);
                while let Some((field, slot)) = fields.next_left(self.types) {
                    if slot.is_some_and(|slot| slot.ty != field.ty) {
                        self.make_dynamic(field.ty);
                    }
                }
                let stored = self.types.record_type(stored);
                self.facts.write(self.types, loc, stored);
                changed = true;
            }
        }
        self.reconfigure_shared();
        changed || !self.facts.pending.is_empty()
    }

    pub(super) fn shared_record(&self, record: PropertiesId) -> Option<PropertiesId> {
        self.shared_records.get(record).copied().flatten()
    }

    pub(super) fn record_location(&mut self, ty: Ty) -> Option<LocId> {
        if let Some(loc) = self.types.record_layout(ty) {
            return self.facts.holds_object(loc).then_some(loc);
        }
        let props = self.structural_record(ty)?;
        (!self.types.is_open(ty)).then(|| self.declared_location(ty, props))
    }

    pub(super) fn join_arms(&mut self, slot: Ty, value: Ty) -> Ty {
        let members = self.types.alternatives(&value).to_vec();
        if slot == value && members.len() == 1
            || !(members.iter()).any(|&member| self.types.record_layout(member).is_some())
        {
            return value;
        }
        let peers = self.flattened(slot);
        let mut joined = members.clone();
        for member in &mut joined {
            let Some(loc) = self.types.record_layout(*member) else {
                continue;
            };
            let mut arms = Vec::new();
            for &arm in &peers {
                if self.types.record_layout(arm).is_none()
                    && let Some(props) = self.structural_record(arm)
                    && self.fits_arm(props, *member)
                {
                    arms.push((arm, props));
                }
            }
            if let [(arm, props)] = arms[..] {
                let declared = self.declared_location(arm, props);
                self.facts.merge_layouts(self.types, loc, declared);
                *member = arm;
            }
        }
        if joined == members {
            value
        } else {
            self.types.union(&joined)
        }
    }

    pub(super) fn flattened(&mut self, ty: Ty) -> Vec<Ty> {
        shapes::generics::Resolver::new(self.ctx, self.decls, self.types).flatten(&[ty], 0)
    }

    fn fits_arm(&mut self, arm: PropertiesId, record: Ty) -> bool {
        let Some(record) = self.types.closed_record(record) else {
            return false;
        };
        let [arm, record] = [arm, record].map(|props| self.types.object_slice(props).to_vec());
        arm.len() == record.len()
            && record.iter().all(|field| {
                arm.iter().any(|slot| {
                    slot.name == field.name && {
                        let [slot, value] = [slot.ty, field.ty].map(|ty| {
                            let members = self.flattened(ty);
                            let shape = self.types.union(&members);
                            self.types.widened(shape)
                        });
                        value == Ty::DYNAMIC
                            || self.types.may_reference(slot) && self.types.may_reference(value)
                            || self.types.may_call(slot) && self.types.may_call(value)
                            || self.types.join(slot, value) == slot
                    }
                })
            })
    }

    pub(super) fn arms_field(&mut self, reader: InstanceId, arms: &[Ty], property: &str) -> Ty {
        let mut stored = Ty::BOTTOM;
        for &arm in arms {
            let declared = builtins::property_type(self.ctx, self.decls, self.types, arm, property)
                .unwrap_or(Ty::VOID);
            let field = self.stored_field(reader, arm, property, declared);
            stored = self.types.join(stored, field);
        }
        stored
    }

    pub(super) fn stored_field(
        &mut self,
        reader: InstanceId,
        object: Ty,
        property: &str,
        declared: Ty,
    ) -> Ty {
        let arms = self.flattened(object);
        if arms.len() > 1 {
            return self.arms_field(reader, &arms, property);
        }
        if let Some((_, loc)) = self.entry_location(object) {
            let absences = self.types.strip_nullish(declared).1;
            let entry = self.facts.read_storage(reader, loc).1;
            return self.types.with_absences(entry, absences);
        }
        let Some(loc) = self.record_location(object) else {
            return declared;
        };
        let layout = self.facts.read_storage(reader, loc).1;
        match builtins::property_type(self.ctx, self.decls, self.types, layout, property) {
            Some(stored) => {
                let annotation = self.annotated_slot(loc, declared);
                self.stored_layout(annotation, stored)
            }
            None => declared,
        }
    }

    pub(super) fn write_field(
        &mut self,
        reader: InstanceId,
        object: Ty,
        property: Option<&str>,
        value: Ty,
    ) -> Option<Ty> {
        let arms = self.flattened(object);
        if arms.len() > 1 {
            let mut stored = None;
            for arm in arms {
                if let Some(slot) = self.write_field(reader, arm, property, value) {
                    stored = Some(self.types.join(stored.unwrap_or(Ty::BOTTOM), slot));
                }
            }
            return stored;
        }
        if let Some((declared, loc)) = self.entry_location(object) {
            let stored = self.stored_layout(declared, value);
            self.write_joined(reader, loc, stored);
            return Some(self.facts.read_storage(reader, loc).1);
        }
        let loc = self.record_location(object)?;
        self.write_slot(reader, loc, property?, value)
    }

    pub(super) fn write_slot(
        &mut self,
        reader: InstanceId,
        loc: LocId,
        property: &str,
        value: Ty,
    ) -> Option<Ty> {
        let layout = self.facts.read_storage(reader, loc).1;
        let position = match self.types.kind(layout) {
            TyKind::Tuple(_) => property.parse().ok()?,
            _ => (self.types.record_fields(layout)?.iter())
                .position(|field| self.types.name_str(field.name) == property)?,
        };
        let declared = self.types.children(self.types.kind(layout)).nth(position)?;
        let annotation = self.annotated_slot(loc, declared);
        let stored = self.contained(reader, loc, (annotation, declared), value);
        let mut slots = 0..;
        let layout = self.types.map_children(layout, |_, slot| {
            if slots.next() == Some(position) {
                stored
            } else {
                slot
            }
        });
        self.facts.write(self.types, loc, layout);
        Some(stored)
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
            || self.types.alternatives(&shape).iter().all(|&member| {
                !self.types.may_reference(member)
                    || builtins::native_kind(self.ctx, self.decls, self.types.kind(member))
                        .is_some()
            })
    }

    /// An object keeps the layout of its creation site.
    pub(super) fn stored_layout(&mut self, declared: Ty, value: Ty) -> Ty {
        if value == Ty::DYNAMIC
            && builtins::dynamic_view(self.ctx, self.decls, self.types, declared)
        {
            return declared;
        }
        if self.types.is_open(declared) {
            return value;
        }
        let kind = self.types.kind(declared);
        let integers = match kind {
            TyKind::Array(item) => {
                (self.types.integer_domain(self.ctx, self.decls, item)).is_some()
            }
            _ => false,
        };
        let domain = self.types.integer_domain(self.ctx, self.decls, declared);
        if integers || domain.is_some_and(|domain| value == Ty::integer_value(domain)) {
            return declared;
        }
        if self.fixes_slot(declared) {
            let shape = self.shape_of(declared);
            let arms = self.flattened(value);
            let value = self.types.union(&arms);
            let stored = placed(self.types, shape, value);
            return if stored == shape { declared } else { stored };
        }
        match (kind, self.types.array_storage_loc(value)) {
            (TyKind::Array(element), Some(loc)) => self.types.tracked_array_ty(element, loc),
            _ => value,
        }
    }

    pub(super) fn slot_layout(
        &mut self,
        reader: InstanceId,
        (declared, stored): (Ty, Ty),
        value: Ty,
    ) -> Ty {
        let value = self.stored_layout(declared, value);
        if !self.types.fixes_layout(stored) {
            return value;
        }
        let joined = self.types.join(stored, value);
        self.shared_slot(reader, joined)
    }

    /// No layout contains itself: a slot in the object at `loc` boxes a value that holds it.
    pub(super) fn unnested(&mut self, loc: LocId, value: Ty) -> Ty {
        if self.facts.holds(self.types, value, loc) {
            self.make_dynamic(value);
            Ty::DYNAMIC
        } else {
            value
        }
    }

    fn contained(&mut self, reader: InstanceId, loc: LocId, slot: (Ty, Ty), value: Ty) -> Ty {
        self.annotate_lists(slot.0, value);
        match self.unnested(loc, value) {
            boxed if boxed != value => boxed,
            _ => self.slot_layout(reader, slot, value),
        }
    }

    pub(super) fn capture_key(
        &mut self,
        owner: CaptureOwner,
        caller: Option<InstanceId>,
        stack: &mut Vec<LocId>,
    ) -> CaptureOwner {
        match owner {
            CaptureOwner::Template(template, Some(Receiver::Object(ty))) => CaptureOwner::Template(
                template,
                Some(Receiver::Object(self.input_shape(
                    ty,
                    caller,
                    Input::Key,
                    stack,
                ))),
            ),
            _ => owner,
        }
    }

    pub(super) fn argument_key(&mut self, inputs: Ty, caller: Option<InstanceId>) -> ArgumentKey {
        ArgumentKey(self.input_shape(inputs, caller, Input::Key, &mut Vec::new()))
    }

    pub(super) fn formal_layout(&mut self, inputs: Ty, caller: Option<InstanceId>) -> Ty {
        let formal = self.input_shape(inputs, caller, Input::Formal, &mut Vec::new());
        self.connect_inputs(inputs, formal);
        formal
    }

    /// The recursion stack belongs to the current position. Repeated siblings
    /// normalize equally and receive independent formal positions.
    fn input_shape(
        &mut self,
        ty: Ty,
        reader: Option<InstanceId>,
        mode: Input,
        stack: &mut Vec<LocId>,
    ) -> Ty {
        if let Input::Key = mode {
            match self.types.kind(ty) {
                TyKind::Func(identity) => {
                    let capture_owner = self.capture_key(identity.capture_owner, reader, stack);
                    return self.types.func(FuncIdentity {
                        capture_owner,
                        ..identity
                    });
                }
                TyKind::Caught(reason) => {
                    let reason = self.input_shape(reason, reader, mode, stack);
                    return self.types.caught_value(reason);
                }
                TyKind::Promise(value, reason) => {
                    let value = self.input_shape(value, reader, mode, stack);
                    let reason = self.input_shape(reason, reader, mode, stack);
                    return self.types.promise_rejecting(value, reason);
                }
                _ => {}
            }
        }
        if let (Some(loc), TyKind::Generic { base, args }) =
            (self.types.record_layout(ty), self.types.kind(ty))
        {
            let (root, stored) = self.facts.read_storage(reader, loc);
            if stack.contains(&root) {
                return Ty::OPEN;
            }
            stack.push(root);
            let entry = self.map_children(stored, |solver, child| {
                solver.input_shape(child, reader, mode, stack)
            });
            stack.pop();
            return match mode {
                Input::Key => {
                    let views = self.types.ty_slice(args).to_vec();
                    let mut key: Vec<Ty> = self.types.children(self.types.kind(entry)).collect();
                    key.extend(views);
                    self.types.generic(base, &key)
                }
                Input::Formal => {
                    let loc = self.facts.alloc_record(entry);
                    self.types.array_at(ty, loc)
                }
            };
        }
        if let Some(shape) = self.types.slot_shape(ty) {
            let mapped = self.input_shape(shape, reader, mode, stack);
            return match mode {
                Input::Key => mapped,
                Input::Formal => {
                    let loc = self.facts.alloc_record(mapped);
                    self.types.array_at(mapped, loc)
                }
            };
        }
        let shape = self.types.kind(ty);
        let loc = match (mode, shape) {
            (Input::Key, TyKind::Cell { loc, .. }) => Some(loc),
            _ => self.types.array_storage_loc(ty),
        };
        let Some(loc) = loc else {
            return self.map_children(ty, |solver, child| {
                solver.input_shape(child, reader, mode, stack)
            });
        };
        let (root, stored) = self.facts.read_storage(reader, loc);
        if stack.contains(&root) {
            return Ty::OPEN;
        }
        let element = match shape {
            TyKind::Array(element) => element,
            _ => stored,
        };
        let seed = if stored == Ty::DYNAMIC || self.types.annotates_function(element) {
            stored
        } else {
            element
        };
        stack.push(root);
        let item = self.input_shape(seed, reader, mode, stack);
        stack.pop();
        match (mode, shape) {
            (Input::Formal, _) => {
                let item = self.declaration_layout(item);
                let formal = self.facts.alloc(item);
                let declared = self.facts.annotation(root);
                self.facts.annotate(formal, declared);
                self.types.array_at(ty, formal)
            }
            (
                _,
                TyKind::Cell {
                    kind: CellKind::Promise,
                    ..
                },
            ) => {
                let reason = reader.map_or(Ty::BOXED_REASON, |id| self.promise_reason(id, ty));
                self.types.promise_rejecting(item, reason)
            }
            _ => {
                let item = if item == Ty::BOTTOM { Ty::OPEN } else { item };
                self.types.array_storage_key(item)
            }
        }
    }

    /// Allocate once when installing a declaration. Each nested array position has
    /// its own layout even when two positions have the same syntactic type.
    pub(super) fn declaration_layout(&mut self, ty: Ty) -> Ty {
        let mapped = match self.types.kind(ty) {
            TyKind::Tuple(_) | TyKind::Array(_) | TyKind::Promise(..) | TyKind::Union(_) => {
                self.map_children(ty, |solver, child| solver.declaration_layout(child))
            }
            TyKind::Generic { base, args }
                if crate::source::CollectionKind::from_type_name(base.get(self.ctx)).is_some()
                    && self.decls.unshadowed(base) =>
            {
                let entry = self.types.ty_slice(args).to_vec();
                let entry = self.entry_layout(base, &entry);
                let loc = self.facts.alloc_record(entry);
                return self.types.array_at(ty, loc);
            }
            TyKind::Object { .. } | TyKind::Named(_) | TyKind::Generic { .. } => {
                if self.entry_location(ty).is_none() {
                    self.record_location(ty);
                }
                return ty;
            }
            _ => return ty,
        };
        if let TyKind::Tuple(_) = self.types.kind(mapped) {
            return self.locate_tuples(mapped);
        }
        if let TyKind::Array(element) = self.types.kind(mapped)
            && self.types.tracked_array(mapped).is_none()
            && element != Ty::DYNAMIC
            && !self.types.is_open(element)
            && !self.types.annotates_function(element)
            && self
                .types
                .integer_domain(self.ctx, self.decls, element)
                .is_none()
        {
            let loc = self.facts.alloc(element);
            self.facts.annotate(loc, element);
            return self.types.tracked_array_ty(element, loc);
        }
        mapped
    }

    pub(super) fn locate_tuples(&mut self, ty: Ty) -> Ty {
        if self.types.object_layout(ty).is_some() || self.types.is_open(ty) {
            return ty;
        }
        let kind = self.types.kind(ty);
        if !matches!(
            kind,
            TyKind::Tuple(_) | TyKind::Array(_) | TyKind::Promise(..) | TyKind::Union(_)
        ) {
            return ty;
        }
        let ty = self.map_children(ty, Self::locate_tuples);
        if !matches!(kind, TyKind::Tuple(_)) {
            return ty;
        }
        let loc = self.shared_location([ty; 2], Facts::alloc_record, |_| ty);
        self.types.array_at(ty, loc)
    }

    /// Connect corresponding mutable positions, including nested positions of
    /// already declared storage. Sharing a carrier never determines identity.
    pub(super) fn require_layout(&mut self, left: Ty, right: Ty) {
        self.align_layouts(left, right, Alignment::Storage, &mut Vec::new())
    }

    /// Connect the arguments of a call to the parameters of the instance that it selects.
    pub(super) fn connect_inputs(&mut self, actual: Ty, formal: Ty) {
        self.align_layouts(actual, formal, Alignment::Call, &mut Vec::new())
    }

    fn align_layouts(
        &mut self,
        left: Ty,
        right: Ty,
        alignment: Alignment,
        seen: &mut Vec<(LocId, LocId)>,
    ) {
        if left == right || !self.types.has_layout(left) || !self.types.has_layout(right) {
            return;
        }
        if let TyKind::Union(span) = self.types.kind(left) {
            for id in self.types.items(span) {
                self.align_layouts(self.types[id], right, alignment, seen);
            }
        } else if let TyKind::Union(span) = self.types.kind(right) {
            for id in self.types.items(span) {
                self.align_layouts(left, self.types[id], alignment, seen);
            }
        } else if let Some((a, b)) = (self.types.array_storage_loc(left))
            .zip(self.types.array_storage_loc(right))
            .or_else(|| (self.types.record_layout(left)).zip(self.types.record_layout(right)))
        {
            let (a, x) = self.facts.read_layout(a);
            let (b, y) = self.facts.read_layout(b);
            // Equal elements agree for now. If a projected write
            // changes one side, both reads above will be reconsidered before
            // fixing a common layout. Either call may need a new signature.
            if a == b
                || x == Ty::BOTTOM
                || y == Ty::BOTTOM
                || x == y && alignment == Alignment::Call
                || seen.contains(&(a.min(b), a.max(b)))
            {
                return;
            }
            seen.push((a.min(b), a.max(b)));
            if self.facts.holds_object(a)
                && self.facts.holds_object(b)
                && !(self.types).describe_one_object(self.types.kind(x), self.types.kind(y))
            {
                return;
            }
            if self.facts.can_share_locations(self.types, a, b) {
                self.align_layouts(x, y, alignment, seen);
                self.facts.merge_layouts(self.types, a, b);
                self.box_members(a);
            } else {
                for root in [a, b] {
                    self.facts.write(self.types, root, Ty::DYNAMIC);
                }
                self.facts.merge_layouts(self.types, a, b);
            }
        } else if let Some(mut pairs) = self
            .types
            .storage_pairs(self.types.kind(left), self.types.kind(right))
        {
            while let Some((a, b)) = pairs.next_match(self.types) {
                self.align_layouts(a, b, alignment, seen);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Alignment {
    /// One place holds both arrays.
    Storage,
    /// A later change can still give the call another instance.
    Call,
}
