//! Callable array identity belongs to runtime storage. Specializations share its element layout.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ArgumentKey(Ty);

#[derive(Default)]
pub(super) struct ArrayLayouts {
    literals: HashMap<Ty, (LocId, Ty)>,
    arguments: HashMap<Ty, Box<[LocId]>>,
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

    /// Fresh arrays share a specialization once their element layouts agree. An unresolved
    /// array keeps its own location until a write wakes the caller.
    pub(super) fn array_argument_key(
        &mut self,
        inputs: Ty,
        caller: Option<InstanceId>,
    ) -> ArgumentKey {
        let mut locations = Vec::new();
        let mut parameters = HashMap::new();
        let key = self.types.rewrite(inputs, &mut |types, ty| {
            let TyKind::Cell {
                loc,
                kind: CellKind::Array,
            } = types.kind(ty)
            else {
                return None;
            };
            let element = if let Some(&(_, seed)) = self.arrays.literals.get(&ty) {
                seed
            } else if let Some(caller) = caller {
                let (root, value) = self.facts.resolve(loc);
                self.subscriptions.read(caller, Fact::Storage(root));
                if types.is_open(value) { ty } else { value }
            } else {
                ty
            };
            Some(*parameters.entry(loc).or_insert_with(|| {
                let parameter = types.array_parameter(element, locations.len());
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
