//! Signature shapes and structural constraints for mutable storage.
use super::*;
use crate::engine::types::{ChildPairs, TypeContext};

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
    /// The view's cell records the types of its written iterator keys. An untouched view has none.
    pub(super) fn view_storage(&mut self, expr: &Expr, ty: Ty) -> Ty {
        let Some(site) = self.index.expressions.index(expr) else {
            return ty;
        };
        let loc = *self
            .iterator_views
            .entry(site, || self.facts.alloc(Ty::NEVER));
        self.types.array_at(ty, loc)
    }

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
            )
        })
    }

    pub(super) fn declared_storage(
        &mut self,
        reader: Option<InstanceId>,
        declared: Ty,
        value: Ty,
    ) -> Ty {
        self.annotated_layout(Annotation::View(reader), declared, value, None)
    }

    pub(super) fn local_storage(
        &mut self,
        inst: InstanceId,
        declared: Ty,
        value: Ty,
        current: Option<Ty>,
    ) -> Ty {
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
            let (root, stored) = self.subscriptions.read_storage(&self.facts, reader, loc);
            match annotation {
                Annotation::View(_) => {
                    if matches!(self.types.kind(value), TyKind::Cell { .. }) {
                        return value;
                    }
                    if self.types.has_func(stored)
                        || stored == Ty::DYNAMIC && element != Ty::DYNAMIC
                        || self.types.may_be_undefined(stored)
                            && !self.types.may_be_undefined(element)
                            && !self.facts.declared_arrays.contains(root.index())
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
                    if self.types.kind(expected).nominal().is_some()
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
                    self.facts.declared_arrays.insert(root.index());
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
            solver.annotated_layout(annotation, child, source, prior)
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
        self.require_layout(inputs, formal);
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
        if let Some(loc) = self.types.view_properties(ty)
            && let TyKind::Named(name) = self.types.kind(ty)
        {
            let (_, state) = self.subscriptions.read_storage(&self.facts, reader, loc);
            return match mode {
                Input::Key => self.types.iterator_view_key(name, state),
                Input::Formal => self.types.array_at(ty, self.facts.alloc(state)),
            };
        }
        if let Some(shape) = self.types.tuple_shape(ty) {
            let mapped = self.input_shape(shape, reader, mode, stack);
            return match mode {
                Input::Key => mapped,
                Input::Formal => self.types.array_at(mapped, self.facts.alloc(Ty::BOTTOM)),
            };
        }
        if let Some(loc) = self.types.array_storage_loc(ty) {
            let (root, stored) = self.subscriptions.read_storage(&self.facts, reader, loc);
            if stack.contains(&root) {
                return Ty::OPEN;
            }
            let seed = match self.types.kind(ty) {
                TyKind::Array(element) if !self.types.annotates_function(element) => element,
                _ => stored,
            };
            stack.push(root);
            let element = self.input_shape(seed, reader, mode, stack);
            stack.pop();
            return match mode {
                Input::Key => {
                    let element = if element == Ty::BOTTOM {
                        Ty::OPEN
                    } else {
                        element
                    };
                    if matches!(self.types.kind(ty), TyKind::Cell { .. }) {
                        self.types.inferred_array_key(element)
                    } else {
                        self.types.array(element)
                    }
                }
                Input::Formal => {
                    // A typed seed can contain bare arrays. Give those children
                    // positions before joining the formal with the first actual.
                    let element = self.declaration_layout(element);
                    let slot = self.facts.alloc(element);
                    self.types.array_at_state(ty, element, slot)
                }
            };
        }
        if let Input::Key = mode
            && let TyKind::Cell { loc, kind } = self.types.kind(ty)
        {
            let (root, state) = self.subscriptions.read_storage(&self.facts, reader, loc);
            if stack.contains(&root) {
                return Ty::OPEN;
            }
            stack.push(root);
            let item = self.input_shape(state, reader, mode, stack);
            stack.pop();
            return match kind {
                CellKind::Promise => {
                    let reason = reader.map_or(Ty::BOXED_REASON, |id| self.promise_reason(id, ty));
                    self.types.promise_rejecting(item, reason)
                }
                CellKind::Dict => self.types.object(&[], Some(item)),
                _ => unreachable!(),
            };
        }
        self.map_children(ty, |solver, child| {
            solver.input_shape(child, reader, mode, stack)
        })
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
        if self.types.ty_slice(members).iter().all(|&member| {
            matches!(
                self.types.kind(member),
                TyKind::Array(_)
                    | TyKind::Cell {
                        kind: CellKind::Array | CellKind::LocalArray,
                        ..
                    }
            )
        }) {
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

    pub(super) fn constrain_slot_layout(
        &mut self,
        reader: InstanceId,
        slot: LocId,
        source: Ty,
    ) -> bool {
        let target = self.read_loc(slot, reader);
        if self.types.array_storage_loc(target).is_some() {
            return self.require_layout(target, source);
        }
        let TyKind::Array(stored) = self.types.kind(target) else {
            return self.require_layout(target, source);
        };
        let incoming = match self.types.array_storage_loc(source) {
            Some(loc) => self.read_loc(loc, reader),
            None => match self.types.kind(source) {
                TyKind::Array(element) => element,
                _ => return false,
            },
        };
        if stored != incoming
            && let Some(element) = self.shared_array_element(stored, incoming)
        {
            let layout = self.types.array(element);
            self.constrain_array_element(source, layout);
            if layout != target {
                self.facts.set(slot, layout);
                return true;
            }
        }
        false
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
    pub(super) fn require_layout(&mut self, left: Ty, right: Ty) -> bool {
        if left == right || !self.types.has_layout(left) || !self.types.has_layout(right) {
            return false;
        }
        self.align_layouts(left, right, &mut Vec::new())
    }

    fn align_layouts(&mut self, left: Ty, right: Ty, seen: &mut Vec<(LocId, LocId)>) -> bool {
        if left == right {
            return false;
        }
        let mut changed = false;
        if let TyKind::Union(span) = self.types.kind(left) {
            for member in self.types.ty_slice(span).to_vec() {
                changed |= self.align_layouts(member, right, seen);
            }
        } else if matches!(self.types.kind(right), TyKind::Union(_)) {
            return self.align_layouts(right, left, seen);
        } else if let (Some(a), Some(b)) = (
            self.types.view_properties(left),
            self.types.view_properties(right),
        ) {
            if self.types.kind(left) == self.types.kind(right)
                && self.facts.root(a) != self.facts.root(b)
            {
                self.facts.merge_layouts(self.types, a, b);
                changed = true;
            }
        } else if let (Some(a), Some(b)) = (
            self.types.array_storage_loc(left),
            self.types.array_storage_loc(right),
        ) {
            let reader = self.active_site.map(|(instance, _)| instance);
            let (a, x) = self.subscriptions.read_storage(&self.facts, reader, a);
            let (b, y) = self.subscriptions.read_storage(&self.facts, reader, b);
            // An empty input receives its first element from a projected write.
            // A provisional signature cannot choose it for all of its callers.
            if a == b || x == Ty::BOTTOM || y == Ty::BOTTOM || seen.contains(&(a.min(b), a.max(b)))
            {
                return false;
            }
            seen.push((a.min(b), a.max(b)));
            if self.facts.can_share_locations(self.types, a, b) {
                self.align_layouts(x, y, seen);
                self.facts.merge_layouts(self.types, a, b);
                changed = true;
            }
        } else if let Some(mut pairs) = self
            .types
            .storage_pairs(self.types.kind(left), self.types.kind(right))
        {
            while let Some((a, b)) = pairs.next_match(self.types) {
                changed |= self.align_layouts(a, b, seen);
            }
        }
        changed
    }
}
