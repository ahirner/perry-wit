//! Signature shapes and structural constraints for mutable storage.
use super::*;
use crate::engine::types::{ChildPairs, PropertiesId, TypeContext};
use perry_mir::iteration::IterableRecord;
use perry_mir::join::Monotone;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(pub(super) Ty);

#[derive(Clone, Copy)]
enum Input {
    Key,
    Formal,
}

#[derive(Clone, Copy)]
enum Annotation {
    View(Option<InstanceId>),
    Local(InstanceId),
}

impl TypeTable {
    pub(super) fn storage_pairs(&self, left: TyKind, right: TyKind) -> Option<ChildPairs> {
        // A dictionary's named fields refine its indexed values. Only closed
        // records have independent field storage.
        match (left, right) {
            (TyKind::Tuple(_), _) => self.paired_tuples(left, right),
            (TyKind::Object { index: Some(_), .. }, _)
            | (_, TyKind::Object { index: Some(_), .. })
            | (TyKind::Signature { .. }, _) => None,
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
        let joined = self.types.join(a, b);
        self.facts.join_layouts(self.types, joined)
    }

    pub(super) fn structural_annotation(&self, ty: Ty) -> bool {
        use shapes::generics::Declaration;
        self.types.kind(ty).nominal().is_some_and(|(name, _)| {
            matches!(
                self.decls.declaration(name),
                Some(Declaration::Alias(_) | Declaration::Interface(_))
            ) || self.decls.unshadowed(name) && shapes::generics::record_utility(name.get(self.ctx))
        })
    }

    pub(super) fn structural_record(&mut self, ty: Ty) -> Option<PropertiesId> {
        if self.structural_annotation(ty) {
            shapes::generics::Resolver::new(self.ctx, self.decls, self.types).record(ty, 0)
        } else {
            self.types.closed_record(ty)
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

    /// Passing an existing object through a structural annotation preserves its identity.
    /// Fresh literals can instead adopt their destination layout at construction.
    pub(super) fn identity_view(&mut self, declared: Ty, value: Ty) -> bool {
        let actual = self.types.strip_nullish(value).0;
        if declared == actual {
            return false;
        }
        let (record, _) = self.types.strip_nullish(declared);
        if actual == Ty::DYNAMIC {
            let structure = shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                .structure(record)
                .unwrap_or(record);
            let element = match self.types.kind(structure) {
                TyKind::Object { index: Some(_), .. } | TyKind::Promise(..) => return true,
                TyKind::Array(element) => element,
                _ => structure,
            };
            return self.collection_kind(element).is_some()
                || self
                    .index
                    .hierarchy_annotation(self.decls, self.types.kind(record));
        }
        if let Some(kind) = self.collection_kind(record) {
            return self.collection_kind(actual) == Some(kind);
        }
        let Some(view) = self.structural_record(record) else {
            return false;
        };
        let fields = self.types.object_slice(view);
        if fields.is_empty() {
            return false;
        }
        // An early return may have only its nullish arm. Publishing the
        // declaration here would also seed a competing object layout.
        match actual {
            Ty::BOTTOM => return true,
            Ty::VOID => return self.types.accepts(declared, value),
            _ => {}
        }
        if let TyKind::ClassInst(class) = self.types.kind(actual) {
            return fields.iter().all(|f| {
                self.class_field_loc(class, self.types.name_str(f.name))
                    .is_some()
            });
        }
        let Some(props) = self.types.closed_record(actual) else {
            return false;
        };
        let mut fields = ChildPairs::fields(view, props);
        while let Some((wanted, found)) = fields.next_left(self.types) {
            let Some(found) = found else {
                if wanted.optional {
                    continue;
                }
                return false;
            };
            let (ty, _) = self.types.strip_nullish(found.ty);
            if wanted.ty != ty
                && self.types.closed_record(ty).is_some()
                && !self.identity_view(wanted.ty, ty)
            {
                return false;
            }
        }
        true
    }

    pub(super) fn result_layout(&mut self, reader: InstanceId, declared: Ty, value: Ty) -> Ty {
        if self.types.kind(declared).is_array() && value == Ty::BOTTOM {
            return value;
        }
        if self.types.is_open(declared)
            || self.types.accepts(declared, value)
            || self.identity_view(declared, value)
        {
            value
        } else {
            self.declared_storage(Some(reader), declared, value)
        }
    }

    pub(super) fn declared_storage(
        &mut self,
        reader: Option<InstanceId>,
        declared: Ty,
        value: Ty,
    ) -> Ty {
        self.annotated_layout(Annotation::View(reader), declared, value, None)
    }

    pub(super) fn array_annotation(&mut self, declared: Ty) -> bool {
        let present = self.types.strip_nullish(declared).0;
        let kind = self.types.kind(present);
        kind.is_array() || matches!(kind, TyKind::Tuple(_))
    }

    pub(super) fn needs_array_properties(
        &mut self,
        reader: InstanceId,
        mut declared: Ty,
        mut origin: Provenance,
    ) -> bool {
        let mut entered = smallvec::SmallVec::<[Ty; 2]>::new();
        while !self.array_annotation(declared) {
            let present = self.types.strip_nullish(declared).0;
            let entry = shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                .index_signature(present);
            match entry {
                Some(entry) if !entered.contains(&entry) => {
                    entered.push(entry);
                    let entries =
                        origins::Selector::Member(origins::Part::Data, origins::Property::Any);
                    origin = self.read_projection(reader, origin, entries).0;
                    declared = entry;
                }
                _ => return false,
            }
        }
        self.facts.property_array(reader, origin)
    }

    pub(super) fn local_storage(
        &mut self,
        inst: InstanceId,
        declared: Ty,
        value: Ty,
        current: Option<Ty>,
    ) -> Ty {
        if value == Ty::DYNAMIC
            && let Some(props) = self.structural_record(declared)
        {
            if let Some(view) = current.filter(|&ty| self.types.has_layout(ty)) {
                return view;
            }
            let record = self.types.record_type(props);
            let projected = self.declaration_layout(record);
            return if record == projected {
                declared
            } else {
                projected
            };
        }
        if let Some(record) = self
            .types
            .shared_record(self.ctx, self.decls, declared, value)
        {
            return record;
        }
        self.annotated_layout(Annotation::Local(inst), declared, value, current)
    }

    fn annotated_layout(
        &mut self,
        annotation: Annotation,
        declared: Ty,
        value: Ty,
        current: Option<Ty>,
    ) -> Ty {
        let kind = self.types.kind(declared);
        if let TyKind::Array(element) = kind {
            let Some(loc) = self.types.array_storage_loc(value) else {
                return declared;
            };
            if self
                .types
                .integer_domain(self.ctx, self.decls, element)
                .is_some()
            {
                return declared;
            }
            let reader = match annotation {
                Annotation::View(reader) => reader,
                Annotation::Local(reader) => Some(reader),
            };
            let (root, stored) = self.facts.read_storage(reader, loc);
            if stored == Ty::DYNAMIC && self.array_annotation(element) {
                return value;
            }
            match annotation {
                Annotation::View(_) => {
                    let TyKind::Array(source) = self.types.kind(value) else {
                        return value;
                    };
                    let admits = self.types.strip_nullish(element).1;
                    if self.types.has_func(stored)
                        || stored == Ty::DYNAMIC && element != Ty::DYNAMIC
                        || !self.types.strip_nullish(source).1.is_subset_of(admits)
                        || !self.facts.can_share_elements(self.types, element, stored)
                    {
                        return declared;
                    }
                }
                Annotation::Local(_) => {
                    if element == Ty::DYNAMIC || self.types.contains_func(stored) {
                        return declared;
                    }
                    let (present, absence) = self.types.strip_nullish(stored);
                    let (expected, _) = self.types.strip_nullish(element);
                    if let Some(record) = self
                        .types
                        .shared_record(self.ctx, self.decls, stored, element)
                    {
                        self.facts.set(root, record);
                    } else if self.types.kind(expected).nominal().is_some()
                        && (stored == Ty::BOTTOM || self.types.closed_record(present).is_some())
                    {
                        let target =
                            absence.map_or(element, |abs| self.types.with_absences(element, abs));
                        self.facts.set(root, target);
                    } else if !current
                        .and_then(|ty| self.types.array_storage_loc(ty))
                        .is_some_and(|prev| self.facts.root(prev) == root)
                    {
                        if stored == Ty::DYNAMIC
                            || !self.facts.can_share_elements(self.types, element, stored)
                        {
                            return declared;
                        }
                        let layout = if stored == Ty::BOTTOM {
                            self.declaration_layout(element)
                        } else {
                            self.require_layout(stored, element);
                            element
                        };
                        self.facts.write(self.types, root, layout);
                    }
                    if self.facts.declared_arrays.insert(root.index()) {
                        self.facts.mark(Fact::Storage(root));
                    }
                }
            }
            return self.types.tracked_array_ty(element, loc);
        }
        let Some(pairs) = self.types.storage_pairs(kind, self.types.kind(value)) else {
            if self.structural_annotation(declared)
                && self.types.has_tracked_array(value)
                && let Some(shape) =
                    shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                        .structure(declared)
                && shape != declared
                && matches!(
                    self.types.kind(shape),
                    TyKind::Object { .. }
                        | TyKind::Array(_)
                        | TyKind::Tuple(_)
                        | TyKind::Promise(..)
                )
            {
                // Recursive back edges project the declaration itself. All
                // unfoldings must see the same finite set of field layouts.
                if let Some(props) = self.types.closed_record(shape)
                    && self.types.contains_ty(shape, declared)
                {
                    let layout = match self.types.record_layout(props) {
                        Some(fields) => self.types.record_type(fields),
                        None => {
                            let layout = self.declaration_layout(shape);
                            if let Some(fields) = self.types.closed_record(layout) {
                                self.types.set_record_layout(props, fields);
                            }
                            layout
                        }
                    };
                    self.require_layout(layout, value);
                    return declared;
                }
                let storage = self.annotated_layout(annotation, shape, value, current);
                if storage != shape {
                    return storage;
                }
            }
            return declared;
        };
        let previous = current.and_then(|ty| self.types.storage_pairs(kind, self.types.kind(ty)));
        let mapped = pairs.map_left(self, declared, previous, |solver, child, source, prior| {
            if source == Ty::DYNAMIC && solver.array_annotation(child) {
                source
            } else {
                solver.annotated_layout(annotation, child, source, prior)
            }
        });
        match self.types.tuple_layout(value) {
            Some(loc) => self.types.array_at(mapped, loc),
            None => mapped,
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
        if let Some(shape) = self.types.tuple_shape(ty) {
            let mapped = self.input_shape(shape, reader, mode, stack);
            return match mode {
                Input::Key => mapped,
                Input::Formal => self.types.array_at(mapped, self.facts.alloc(Ty::BOTTOM)),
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
        let (seed, declared) = element.array_key(
            stored,
            self.facts.declared_arrays.contains(root.index()),
            self.types.annotates_function(element),
        );
        stack.push(root);
        let item = self.input_shape(seed, reader, mode, stack);
        stack.pop();
        match (mode, shape) {
            (Input::Formal, _) => {
                let item = self.declaration_layout(item);
                let formal = self.facts.alloc(item);
                if declared {
                    self.facts.declared_arrays.insert(formal.index());
                }
                self.types.array_at_state(ty, item, formal)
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
                self.types.array_storage_key(item, declared)
            }
        }
    }

    pub(super) fn shared_array_argument(&mut self, ty: Ty) -> Ty {
        self.facts.join_layouts(self.types, ty)
    }

    /// A receiver with distinct native array layouts uses the boxed representation of their union.
    pub(super) fn array_receiver(&mut self, reader: InstanceId, ty: Ty) -> Ty {
        let shared = self.shared_array_argument(ty);
        let TyKind::Union(members) = self.types.kind(shared) else {
            return shared;
        };
        if self
            .types
            .ty_slice(members)
            .iter()
            .all(|&member| self.types.kind(member).is_array())
        {
            let layout = self.resolve_cell_read(reader, shared);
            match self.types.kind(layout) {
                TyKind::Array(_) => return layout,
                TyKind::Union(_) => {
                    self.make_dynamic(shared);
                    return Ty::DYNAMIC;
                }
                _ => {}
            }
        }
        shared
    }

    pub(super) fn shared_array_element(&mut self, stored: Ty, incoming: Ty) -> Option<Ty> {
        (stored == incoming
            || incoming == Ty::DYNAMIC
            || stored == Ty::DYNAMIC
            || self.types.is_nullish_only(incoming)
            || self.types.strip_nullish(stored).0 == self.types.strip_nullish(incoming).0)
            .then(|| self.types.join(stored, incoming))
    }

    pub(super) fn constrain_slot_layout(&mut self, reader: InstanceId, slot: LocId, source: Ty) {
        let target = self.facts.read_storage(reader, slot).1;
        if self.types.array_storage_loc(target).is_some() {
            return self.require_layout(target, source);
        }
        let TyKind::Array(stored) = self.types.kind(target) else {
            return self.require_layout(target, source);
        };
        let incoming = match self.types.array_storage_loc(source) {
            Some(loc) => self.facts.read_storage(reader, loc).1,
            None => match self.types.kind(source) {
                TyKind::Array(element) => element,
                _ => return,
            },
        };
        if stored != incoming
            && let Some(element) = self.shared_array_element(stored, incoming)
        {
            let layout = self.types.array(element);
            self.constrain_array_element(source, layout);
            self.facts.set(slot, layout);
        }
    }

    /// Allocate once when installing a declaration. Each nested array position has
    /// its own layout even when two positions have the same syntactic type.
    pub(super) fn declaration_layout(&mut self, ty: Ty) -> Ty {
        use crate::engine::types::{Slot, try_map_slots};
        let kind = self.types.kind(ty);
        if !matches!(
            kind,
            TyKind::Object { .. }
                | TyKind::Tuple(_)
                | TyKind::Array(_)
                | TyKind::Promise(..)
                | TyKind::Union(_)
        ) {
            return ty;
        }
        let Ok(mapped) = try_map_slots(self, ty, |solver, role, child| {
            let value = match (kind, role) {
                (TyKind::Object { index: Some(_), .. }, Slot::Property(..)) => child,
                _ => solver.declaration_layout(child),
            };
            Ok::<_, std::convert::Infallible>(value)
        });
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
            self.facts.declared_arrays.insert(loc.index());
            return self.types.tracked_array_ty(element, loc);
        }
        mapped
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
        } else if matches!(self.types.kind(right), TyKind::Union(_)) {
            self.align_layouts(right, left, alignment, seen);
        } else if let (Some(a), Some(b)) = (
            self.types.array_storage_loc(left),
            self.types.array_storage_loc(right),
        ) {
            let (a, x) = self.facts.read_layout(a);
            let (b, y) = self.facts.read_layout(b);
            let call = alignment == Alignment::Call;
            let undeclared =
                [a, b].map(|root| !self.facts.declared_arrays.contains(root.index())) == [true; 2];
            let cells = [left, right].map(|ty| self.types.kind(ty).is_array_cell()) == [true; 2];
            // Equal undeclared elements agree for now. If a projected write
            // changes one side, both reads above will be reconsidered before
            // fixing a common layout. Either call may need a new signature.
            if a == b
                || x == Ty::BOTTOM
                || y == Ty::BOTTOM
                || x == y && undeclared && (call || cells)
                || seen.contains(&(a.min(b), a.max(b)))
            {
                return;
            }
            seen.push((a.min(b), a.max(b)));
            // Undeclared arrays that select one instance had equal elements when they did.
            let flat = !self.types.has_layout(x) && !self.types.has_layout(y);
            if call && undeclared && flat || self.facts.can_share_locations(self.types, a, b) {
                self.align_layouts(x, y, alignment, seen);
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
