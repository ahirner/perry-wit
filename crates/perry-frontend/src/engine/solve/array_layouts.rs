//! Callable array identity belongs to runtime storage. Specializations share its element layout.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(pub(super) Ty);

#[derive(Clone, Copy)]
pub(super) struct ArrayBinding {
    loc: LocId,
    state: Ty,
    literal: bool,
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
    arguments: HashMap<Ty, Box<[LocId]>>,
    instance_params: IdxVec<InstanceId, InstanceArrayParams>,
}

impl ArrayLayouts {
    pub(super) fn contains(&self, types: &TypeTable, ty: Ty) -> bool {
        !self.literals.is_empty()
            && (self.literals.contains_key(&ty)
                || types.any_child(ty, &mut |child| self.contains(types, child)))
    }

    fn bindings(&self, ty: Ty) -> &[LocId] {
        self.arguments.get(&ty).map_or(&[], |locs| locs)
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
        self.write_loc(loc, element);
        self.arrays.literals.entry(array).or_insert((loc, element));
        Ok(array)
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
        let key = self.types.rewrite(inputs, &mut |types, ty| {
            let loc = types.array_location(ty)?;
            let (root, value) = self.facts.resolve(loc);
            self.subscriptions.read(caller, Fact::Storage(root));
            if types.is_open(value) {
                has_open = true;
                return None;
            }
            Some(*parameters.entry(root).or_insert_with(|| {
                let literal = self.arrays.literals.contains_key(&ty)
                    || (root != loc
                        && self
                            .arrays
                            .literals
                            .contains_key(&types.cell(root, CellKind::Array)));
                let parameter = types.array_parameter(ty, value, bindings.len());
                bindings.push(ArrayBinding {
                    loc: root,
                    state: value,
                    literal,
                });
                parameter
            }))
        });
        (ArgumentKey(key), bindings, has_open)
    }

    /// Class instances keep their identity as later writes refine their fields' array storage,
    /// sharing only literal array storage keyed by its initial seed.
    pub(super) fn class_argument_key(&mut self, inputs: Ty) -> ArgumentKey {
        let mut locations = Vec::new();
        let mut parameters = HashMap::new();
        let key = self.types.rewrite(inputs, &mut |types, ty| {
            let loc = types.array_location(ty)?;
            let &(_, seed) = self.arrays.literals.get(&ty)?;
            Some(*parameters.entry(loc).or_insert_with(|| {
                let parameter = types.array_parameter(ty, seed, locations.len());
                locations.push(loc);
                parameter
            }))
        });
        if !locations.is_empty() {
            self.arrays
                .arguments
                .entry(inputs)
                .or_insert_with(|| locations.into_boxed_slice());
        }
        ArgumentKey(key)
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
            let (ordinal, element) = args
                .iter()
                .enumerate()
                .find_map(|(i, b)| (b.loc == root).then_some((i, b.state)))
                .or_else(|| {
                    receiver
                        .iter()
                        .enumerate()
                        .find_map(|(i, b)| (b.loc == root).then_some((args.len() + i, b.state)))
                })?;
            Some(types.array_parameter(leaf, element, ordinal))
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
            params.push(param_loc);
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
            Some(types.array_at(leaf, mapped))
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
        let written = self.substitute_array_result(inst_id, written, args, receiver);
        self.write_loc(binding.loc, written);
        let (param_root, _) = self.facts.resolve(param_loc);
        if self.facts.escaped.contains(param_root.index()) {
            let cell = self.types.cell(binding.loc, CellKind::Array);
            self.make_dynamic(cell);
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
        self.types.rewrite(result, &mut |types, leaf| {
            let loc = types.array_location(leaf)?;
            let mapped = params
                .receiver
                .iter()
                .zip(receiver)
                .chain(params.args.iter().zip(args))
                .find_map(|(&param, binding)| (param == loc).then_some(binding.loc))?;
            Some(types.array_at(leaf, mapped))
        })
    }

    pub(super) fn shared_array_argument(&mut self, ty: Ty) -> Ty {
        let TyKind::Union(span) = self.types.kind(ty) else {
            return ty;
        };
        let mut representative = None;
        let mut members = self.types.ty_slice(span).to_vec();
        members.retain(|&member| {
            let TyKind::Cell {
                loc,
                kind: CellKind::Array,
            } = self.types.kind(member)
            else {
                return true;
            };
            if let Some(root) = representative {
                self.facts.share_elements(self.types, root, loc);
                false
            } else {
                representative = Some(loc);
                true
            }
        });
        // An array or tuple that meets an array cell widens to it, as `Types::join` widens a
        // tuple that meets a list.
        if let Some(root) = representative {
            members.retain(|&member| {
                let Some(element) = self.types.listed(member) else {
                    return true;
                };
                self.write_cell(root, element);
                false
            });
        }
        if members.len() == self.types.ty_slice(span).len() {
            return ty;
        }
        self.types.union(&members)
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

    /// Constructor parameters and fields alias the caller's array. All reads must admit the
    /// absence states stored through any of those aliases.
    pub(super) fn share_array_absences(
        &mut self,
        reader: InstanceId,
        slot: LocId,
        source: Ty,
    ) -> bool {
        let array = self.facts[slot];
        let TyKind::Array(stored) = self.types.kind(array) else {
            return false;
        };
        let incoming = match self.types.kind(source) {
            TyKind::Array(element) => element,
            TyKind::Cell { loc, kind } if kind.is_array() => self.read_loc(loc, reader),
            _ => return false,
        };
        self.subscriptions.read(reader, Fact::Storage(slot));
        if stored != incoming
            && let Some(element) = self.shared_array_element(stored, incoming)
        {
            let layout = self.types.array(element);
            self.constrain_array_element(source, layout);
            if layout != array {
                self.facts.set(slot, layout);
                return true;
            }
        }
        false
    }

    pub(super) fn share_array_layouts(&mut self, actual: Ty, original: Ty) {
        if actual != original {
            for (&left, &right) in self
                .arrays
                .bindings(actual)
                .iter()
                .zip(self.arrays.bindings(original))
            {
                self.facts.share_elements(self.types, left, right);
            }
        }
    }

    pub(super) fn share_element_layouts(&mut self, arrays: &[Ty]) {
        let members = arrays.iter().flat_map(|ty| self.types.alternatives(ty));
        let Some(&(first, _)) = members.clone().find_map(|ty| self.arrays.literals.get(ty)) else {
            return;
        };
        let locations: Vec<_> = members
            .filter_map(|&ty| match self.types.kind(ty) {
                TyKind::Cell { loc, kind } if kind.is_array() && loc != first => Some(loc),
                _ => None,
            })
            .collect();
        for other in locations {
            self.facts.share_elements(self.types, first, other);
        }
    }
}
