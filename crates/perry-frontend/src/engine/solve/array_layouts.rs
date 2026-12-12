//! Callable array identity belongs to runtime storage. Specializations share its element layout.
use super::*;
use crate::engine::types::{ChildPairs, TypeContext};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(pub(super) Ty);

#[derive(Clone, Copy)]
pub(super) struct ArrayBinding {
    loc: LocId,
    ty: Ty,
    state: Ty,
    key_state: Ty,
    literal: bool,
    declared: bool,
}

struct DeclaredArray {
    element: Ty,
    value: Ty,
    loc: LocId,
    current: Option<Ty>,
}

#[derive(Default)]
pub(super) struct InstanceArrayParams {
    args: Box<[LocId]>,
    receiver: Box<[LocId]>,
}

#[derive(Default)]
pub(super) struct ArrayLayouts {
    views: crate::engine::plans::SiteRows<LocId>,
    literals: HashMap<Ty, (LocId, Ty)>,
    instance_params: IdxVec<InstanceId, InstanceArrayParams>,
}

impl ArrayLayouts {
    pub(super) fn contains(&self, types: &TypeTable, ty: Ty) -> bool {
        !self.literals.is_empty()
            && (self.literals.contains_key(&ty)
                || types.any_child(ty, &mut |child| self.contains(types, child)))
    }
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
            .arrays
            .views
            .entry(site, || self.facts.alloc(Ty::NEVER));
        self.types.array_at(ty, loc)
    }

    /// The storage of the array `expr` creates with elements of type `element`, whose element
    /// type also takes what code writes into the array.
    pub(super) fn array_storage(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        element: Ty,
    ) -> Result<Ty> {
        let (site, loc, array) = self.storage_site(inst, expr, CellKind::Array)?;
        site.resolution = Some(SiteResolution::TypedArray(array));
        self.write_cell(loc, element);
        self.arrays.literals.entry(array).or_insert((loc, element));
        Ok(array)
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
        self.map_storage(declared, value, None, |solver, array| {
            solver.preserve_array(reader, array)
        })
    }

    pub(super) fn local_storage(
        &mut self,
        inst: InstanceId,
        declared: Ty,
        value: Ty,
        current: Option<Ty>,
    ) -> Ty {
        self.map_storage(declared, value, current, |solver, array| {
            solver.bind_local_array(inst, array)
        })
    }

    fn map_storage(
        &mut self,
        declared: Ty,
        value: Ty,
        current: Option<Ty>,
        array: impl Fn(&mut Self, DeclaredArray) -> Option<Ty> + Copy,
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
            let matched = DeclaredArray {
                element,
                value,
                loc,
                current,
            };
            return array(self, matched).unwrap_or(declared);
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
                let storage = self.map_storage(shape, value, current, array);
                if storage != shape {
                    return storage;
                }
            }
            return declared;
        };
        let previous = current.and_then(|ty| self.types.storage_pairs(kind, self.types.kind(ty)));
        let mapped = pairs.map_left(self, declared, previous, |solver, child, source, prior| {
            solver.map_storage(child, source, prior, array)
        });
        match self.types.tuple_layout(value) {
            Some(loc) => self.types.array_at(mapped, loc),
            None => mapped,
        }
    }

    /// Arguments and results may retain an existing origin without constraining its writes.
    fn preserve_array(&mut self, reader: Option<InstanceId>, array: DeclaredArray) -> Option<Ty> {
        if matches!(self.types.kind(array.value), TyKind::Cell { .. }) {
            return Some(array.value);
        }
        let (root, stored) = self
            .subscriptions
            .read_storage(&self.facts, reader, array.loc);
        let adds_undefined =
            self.types.may_be_undefined(stored) && !self.types.may_be_undefined(array.element);
        if self.types.has_func(stored)
            || stored == Ty::DYNAMIC && array.element != Ty::DYNAMIC
            || adds_undefined && !self.facts.declared_arrays.contains(root.index())
            || !self
                .facts
                .can_share_elements(self.types, array.element, stored)
        {
            return None;
        }
        Some(self.types.tracked_array_ty(array.element, array.loc))
    }

    /// A local constrains each new initializer origin once across solver iterations.
    fn bind_local_array(&mut self, inst: InstanceId, array: DeclaredArray) -> Option<Ty> {
        let element = array.element;
        if element == Ty::DYNAMIC {
            return None;
        }
        let resolved = self.resolve_cell_read(inst, array.value);
        if self.types.contains_func(resolved) {
            return None;
        }
        let root = self.facts.root(array.loc);
        let existing = self.read_loc(array.loc, inst);
        let (decl_present, _) = self.types.strip_nullish(element);
        let (ex_present, ex_abs) = self.types.strip_nullish(existing);
        if self.types.kind(decl_present).nominal().is_some()
            && (existing == Ty::BOTTOM || self.types.closed_record(ex_present).is_some())
        {
            let target = ex_abs.map_or(element, |abs| self.types.with_absences(element, abs));
            self.facts.set(root, target);
            self.facts.declared_arrays.insert(root.index());
            return Some(self.types.tracked_array_ty(target, root));
        }
        let tracked = array
            .current
            .and_then(|ty| self.types.array_storage_loc(ty))
            .is_some_and(|prev| self.facts.root(prev) == root);
        if !tracked {
            if existing == Ty::DYNAMIC
                || !self.facts.can_share_elements(self.types, element, existing)
            {
                return None;
            }
            let layout = if existing == Ty::BOTTOM {
                self.declaration_layout(element)
            } else {
                self.require_layout(existing, element);
                element
            };
            self.facts.write(self.types, root, layout);
            self.facts.declared_arrays.insert(root.index());
        }
        Some(self.types.tracked_array_ty(element, array.loc))
    }

    /// Arrays share a specialization with the same element layout or view property state. Each specialization
    /// owns fresh parameter cells so unrelated callers keep independent storage.
    pub(super) fn array_argument_key(
        &mut self,
        inputs: Ty,
        caller: Option<InstanceId>,
    ) -> (ArgumentKey, Vec<ArrayBinding>, bool) {
        let Some(caller) = caller else {
            return (self.class_argument_key(inputs), Vec::new(), false);
        };
        let mut bindings = Vec::new();
        let mut parameters = HashMap::new();
        let mut has_open = false;
        let mut visiting = Vec::new();
        let key = self.normalize_array_key(
            inputs,
            caller,
            &mut bindings,
            &mut parameters,
            &mut has_open,
            &mut visiting,
        );
        (ArgumentKey(key), bindings, has_open)
    }

    fn normalize_array_key(
        &mut self,
        ty: Ty,
        caller: InstanceId,
        bindings: &mut Vec<ArrayBinding>,
        parameters: &mut HashMap<LocId, Ty>,
        has_open: &mut bool,
        visiting: &mut Vec<LocId>,
    ) -> Ty {
        if let Some(loc) = self.types.array_location(ty) {
            let (root, value) = self.facts.resolve(loc);
            self.subscriptions.read(caller, Fact::Storage(root));
            let seed = self.types.tuple_shape(ty).unwrap_or(value);
            if self.types.is_open(seed) {
                *has_open = true;
                return ty;
            }
            if let Some(&existing) = parameters.get(&root) {
                return existing;
            }
            if visiting.contains(&root) {
                *has_open = true;
                return ty;
            }
            visiting.push(root);
            let key_state =
                self.normalize_array_key(seed, caller, bindings, parameters, has_open, visiting);
            visiting.pop();
            let literal = self.arrays.literals.contains_key(&ty)
                || (root != loc
                    && self
                        .arrays
                        .literals
                        .contains_key(&self.types.cell(root, CellKind::Array)));
            let declared = self.facts.declared_arrays.contains(root.index());
            let parameter = self
                .types
                .array_parameter(ty, key_state, bindings.len(), declared);
            bindings.push(ArrayBinding {
                loc: root,
                ty,
                state: value,
                key_state,
                literal,
                declared,
            });
            parameters.insert(root, parameter);
            return parameter;
        }
        self.map_children(ty, |solver, child| {
            solver.normalize_array_key(child, caller, bindings, parameters, has_open, visiting)
        })
    }

    /// Class instances keep their identity as later writes refine their fields' array storage,
    /// sharing only literal and tracked array storage keyed by its initial seed.
    pub(super) fn class_argument_key(&mut self, inputs: Ty) -> ArgumentKey {
        let mut locations = Vec::new();
        let mut parameters = HashMap::new();
        let mut visiting = Vec::new();
        let key = self.normalize_class_key(inputs, &mut locations, &mut parameters, &mut visiting);
        ArgumentKey(key)
    }

    fn normalize_class_key(
        &mut self,
        ty: Ty,
        locations: &mut Vec<LocId>,
        parameters: &mut HashMap<LocId, Ty>,
        visiting: &mut Vec<LocId>,
    ) -> Ty {
        if let Some(loc) = self.types.array_location(ty)
            && let Some(seed) = self
                .arrays
                .literals
                .get(&ty)
                .map(|&(_, seed)| seed)
                .or_else(|| match self.types.kind(ty) {
                    TyKind::Array(seed) if self.types.tracked_array(ty).is_some() => Some(seed),
                    _ => self.types.tuple_shape(ty),
                })
        {
            if let Some(&existing) = parameters.get(&loc) {
                return existing;
            }
            if visiting.contains(&loc) {
                return ty;
            }
            visiting.push(loc);
            let key_seed = self.normalize_class_key(seed, locations, parameters, visiting);
            visiting.pop();
            let parameter = self
                .types
                .array_parameter(ty, key_seed, locations.len(), false);
            locations.push(loc);
            parameters.insert(loc, parameter);
            return parameter;
        }
        self.map_children(ty, |solver, child| {
            solver.normalize_class_key(child, locations, parameters, visiting)
        })
    }

    /// Normalize any caller array cells captured in inferred type arguments using the same
    /// parameter ordinals as `args` and `receiver`, so generic recursive calls reuse one instance.
    pub(super) fn array_type_arguments_key(
        &mut self,
        type_arguments: Ty,
        args: &[ArrayBinding],
        receiver: &[ArrayBinding],
    ) -> Ty {
        if args.is_empty() && receiver.is_empty() {
            return type_arguments;
        }
        self.types.rewrite(type_arguments, &mut |types, leaf| {
            let loc = types.array_location(leaf)?;
            let (root, _) = self.facts.resolve(loc);
            let (ordinal, element, declared) = args
                .iter()
                .enumerate()
                .find_map(|(i, b)| (b.loc == root).then_some((i, b.key_state, b.declared)))
                .or_else(|| {
                    receiver.iter().enumerate().find_map(|(i, b)| {
                        (b.loc == root).then_some((args.len() + i, b.key_state, b.declared))
                    })
                })?;
            Some(types.array_parameter(leaf, element, ordinal, declared))
        })
    }

    /// Replace normalized caller array cells in `ty` with fresh per-instance parameter cells.
    pub(super) fn parameterize_array_cells(
        &mut self,
        ty: Ty,
        bindings: &[ArrayBinding],
    ) -> (Ty, Box<[LocId]>) {
        if bindings.is_empty() {
            return (ty, Box::new([]));
        }
        let mut params = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let param_loc = self.facts.alloc(binding.state);
            if binding.literal {
                let param_cell = self.types.cell(param_loc, CellKind::Array);
                self.arrays
                    .literals
                    .insert(param_cell, (param_loc, binding.state));
            }
            if binding.declared {
                self.facts.declared_arrays.insert(param_loc.index());
            }
            params.push(param_loc);
        }
        for (binding, &param_loc) in bindings.iter().zip(&params) {
            let rewritten_state = self.rewrite_array_cells(binding.state, bindings, &params);
            self.facts.set(param_loc, rewritten_state);
        }
        let rewritten = self.rewrite_array_cells(ty, bindings, &params);
        (rewritten, params.into_boxed_slice())
    }

    pub(super) fn rewrite_array_cells(
        &mut self,
        ty: Ty,
        bindings: &[ArrayBinding],
        params: &[LocId],
    ) -> Ty {
        if bindings.is_empty() {
            return ty;
        }
        self.types.rewrite(ty, &mut |types, leaf| {
            let loc = types.array_location(leaf)?;
            let (root, _) = self.facts.resolve(loc);
            let mapped = bindings
                .iter()
                .zip(params)
                .find_map(|(binding, &param)| (binding.loc == root).then_some(param))?;
            let state = self.facts[mapped];
            Some(types.array_at_state(leaf, state, mapped))
        })
    }

    pub(super) fn record_instance_array_params(
        &mut self,
        inst_id: InstanceId,
        args: Box<[LocId]>,
        receiver: Box<[LocId]>,
    ) {
        let recorded = self
            .arrays
            .instance_params
            .push(InstanceArrayParams { args, receiver });
        debug_assert_eq!(inst_id, recorded);
    }

    /// Propagate writes, escapes, and self-nesting one way from an instance's parameter cells
    /// back into the caller's array cells.
    pub(super) fn propagate_instance_arrays(
        &mut self,
        caller: InstanceId,
        inst_id: InstanceId,
        args: &[ArrayBinding],
        receiver: &[ArrayBinding],
    ) {
        debug_assert_eq!(args.len(), self.arrays.instance_params[inst_id].args.len());
        for (index, binding) in args.iter().enumerate() {
            let param_loc = self.arrays.instance_params[inst_id].args[index];
            self.propagate_array_binding(caller, inst_id, *binding, param_loc, args, receiver);
        }
        debug_assert_eq!(
            receiver.len(),
            self.arrays.instance_params[inst_id].receiver.len()
        );
        for (index, binding) in receiver.iter().enumerate() {
            let param_loc = self.arrays.instance_params[inst_id].receiver[index];
            self.propagate_array_binding(caller, inst_id, *binding, param_loc, args, receiver);
        }
    }

    fn propagate_array_binding(
        &mut self,
        caller: InstanceId,
        inst_id: InstanceId,
        binding: ArrayBinding,
        param_loc: LocId,
        args: &[ArrayBinding],
        receiver: &[ArrayBinding],
    ) {
        let written = self.read_loc(param_loc, caller);
        if binding.declared
            && self
                .facts
                .can_share_locations(self.types, binding.loc, param_loc)
        {
            let param = self.types.array_at_state(binding.ty, written, param_loc);
            self.require_layout(binding.ty, param);
        } else {
            let written = self.substitute_array_result(inst_id, written, args, receiver);
            self.write_loc(binding.loc, written);
        }
        let (param_root, _) = self.facts.resolve(param_loc);
        if self.facts.escaped.contains(param_root.index()) {
            self.make_dynamic(binding.ty);
        }
        if self.facts.self_nested.contains(param_root.index()) {
            let caller_root = self.facts.root(binding.loc);
            self.facts.self_nested.insert(caller_root.index());
        }
    }

    /// Read `inst_id`'s return location for `reader`, rewriting any returned parameter array
    /// cells back to the caller's cells.
    pub(super) fn read_instance_result(
        &mut self,
        reader: InstanceId,
        inst_id: InstanceId,
        args: &[ArrayBinding],
        receiver: &[ArrayBinding],
    ) -> Ty {
        let ret = self.read_loc(self.instances[inst_id].return_loc, reader);
        self.substitute_array_result(inst_id, ret, args, receiver)
    }

    /// Substitute any parameter array cells returned by `inst_id` back to the caller's cells.
    pub(super) fn substitute_array_result(
        &mut self,
        inst_id: InstanceId,
        result: Ty,
        args: &[ArrayBinding],
        receiver: &[ArrayBinding],
    ) -> Ty {
        if args.is_empty() && receiver.is_empty() {
            return result;
        }
        let params = &self.arrays.instance_params[inst_id];
        let substituted = self.types.rewrite(result, &mut |types, leaf| {
            let loc = types.array_location(leaf)?;
            let root = self.facts.resolve(loc).0;
            let mut origins = params
                .receiver
                .iter()
                .zip(receiver)
                .chain(params.args.iter().zip(args))
                .filter_map(|(&param, binding)| {
                    (self.facts.resolve(param).0 == root).then_some(binding)
                });
            let first = origins.next()?;
            let first = types.array_at_state(first.ty, self.facts[first.loc], first.loc);
            Some(origins.fold(first, |joined, binding| {
                let other = types.array_at_state(binding.ty, self.facts[binding.loc], binding.loc);
                types.join(joined, other)
            }))
        });
        self.facts.join_layouts(self.types, substituted)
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
    fn declaration_layout(&mut self, ty: Ty) -> Ty {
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
        if left == right
            || !self.types.has_tracked_array(left)
            || !self.types.has_tracked_array(right)
        {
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
            self.types.array_storage_loc(left),
            self.types.array_storage_loc(right),
        ) {
            let reader = self.active_site.map(|(instance, _)| instance);
            let (a, x) = self.subscriptions.read_storage(&self.facts, reader, a);
            let (b, y) = self.subscriptions.read_storage(&self.facts, reader, b);
            if a == b || seen.contains(&(a.min(b), a.max(b))) {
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
