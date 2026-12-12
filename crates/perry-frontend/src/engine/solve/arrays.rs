//! Infer element types and callable layouts for array construction.
use super::*;

impl<'h> Solver<'h, '_> {
    /// Native arrays with compatible element layouts can copy their slots, including holes.
    pub(super) fn matching_array_layouts(
        &mut self,
        reader: InstanceId,
        sources: &[Ty],
    ) -> Option<bool> {
        if let [source] = sources
            && self.types.array_storage_loc(*source).is_some()
        {
            return Some(true);
        }
        let mut element = None;
        for &source in sources {
            let source = self.resolve_cell_read(reader, source);
            if source == Ty::BOTTOM {
                return None;
            }
            let TyKind::Array(next) = self.types.kind(source) else {
                return Some(false);
            };
            if !self.is_shaped_as(next, *element.get_or_insert(next)) {
                return Some(false);
            }
        }
        Some(element.is_some())
    }

    pub(super) fn infers_callable_items(&self, item: Ty) -> bool {
        matches!(
            self.types.kind(item),
            TyKind::Signature { .. } | TyKind::Tuple(_)
        ) && self.types.annotates_function(item)
    }

    /// The logical element guides fresh inputs. A callable annotation has no fixed layout,
    /// so its written identities determine how to represent each slot.
    pub(super) fn array_context(&mut self, reader: InstanceId, array: Ty, element: Ty) -> Ty {
        if self.types.annotates_function(element)
            && let Some(loc) = self.types.array_storage_loc(array)
            && let stored = self.read_loc(loc, reader)
            && self.types.contains_func(stored)
        {
            stored
        } else {
            element
        }
    }

    /// Evaluate an array literal in a declared tuple context without flattening its slots into a
    /// homogeneous array.
    fn eval_tuple_literal(
        &mut self,
        s: &mut EvalState<'h>,
        elements: &'h [Expr],
        expected: crate::engine::types::TypeListId,
    ) -> Result<Ty> {
        let mut elem_tys = Vec::with_capacity(elements.len());
        for (i, item) in elements.iter().enumerate() {
            let slot = self.types.ty_slice(expected)[i];
            let ty = self.eval_expected(s, item, Some(slot))?;
            if ty == Ty::BOTTOM {
                return Ok(Ty::BOTTOM);
            }
            self.mark_escaping_env(ty);
            let stored = if self.types.has_func(slot) && self.types.has_func(ty) {
                self.types.join(slot, ty)
            } else {
                ty
            };
            self.record_coercion(s.inst, item, ty, stored);
            if self
                .types
                .is_zero_sized_func(stored, &self.index.capture_free_templates)
            {
                self.record_conversion(s.inst, item, ValueCoercion::Zero);
            }
            elem_tys.push(stored);
        }
        Ok(self.types.tuple(&elem_tys))
    }

    pub(super) fn array_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        elements: &'h [Expr],
        expected: Option<Ty>,
    ) -> Result<Ty> {
        let (element, callable) = match expected.map(|ty| self.types.kind(ty)) {
            Some(TyKind::Tuple(fields)) if elements.len() == self.types.ty_slice(fields).len() => {
                return self.eval_tuple_literal(s, elements, fields);
            }
            Some(TyKind::Array(item)) if self.infers_callable_items(item) => {
                let (site, loc, cell) = self.storage_site(s.inst, expr, CellKind::Array)?;
                site.resolution = Some(SiteResolution::TypedArray(cell));
                let array = self.types.tracked_array_ty(item, loc);
                (Some(self.array_context(s.inst, array, item)), Some(array))
            }
            Some(TyKind::Array(item)) if elements.is_empty() && self.types.fixes_layout(item) => {
                return Ok(self.types.array(item));
            }
            _ if elements.is_empty() => return self.alloc_expr_cell(s.inst, expr, CellKind::Array),
            Some(TyKind::Array(item)) => (Some(item), None),
            _ => (None, None),
        };
        let elem_tys = match element {
            Some(element) if element != Ty::OPEN => elements
                .iter()
                .map(|e| self.contextual_literal(s, e, element))
                .collect::<Result<Vec<_>>>()?,
            _ => self.eval_args(s, elements)?,
        };
        if elem_tys.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        if let Some(array) = callable {
            self.push_values(s.inst, array, elements, &elem_tys);
            return Ok(array);
        }
        for &et in &elem_tys {
            self.mark_escaping_env(et);
        }
        let joined = elem_tys
            .iter()
            .copied()
            .fold(Ty::BOTTOM, |acc, t| self.join_values(acc, t));
        let joined = self.escaping_type(s.inst, joined);
        if element == Some(Ty::OPEN) || self.types.has_func(joined) || joined == Ty::DYNAMIC {
            let array = self.array_storage(s.inst, expr, joined)?;
            self.coerce_array_write(s.inst, array, elements, &elem_tys);
            return Ok(array);
        }
        if self.types.contains_func(joined) {
            let array = self.types.array(joined);
            let (present, absence) = self.types.strip_nullish(joined);
            if absence.is_some() && present != Ty::VOID {
                self.record_site(s.inst, expr, SiteResolution::TypedArray(array));
            }
            return Ok(array);
        }
        let array = self.tracked_array_storage(s.inst, expr, joined)?;
        self.coerce_array_write(s.inst, array, elements, &elem_tys);
        Ok(array)
    }

    /// The result of type `ty` of the built-in `expr`: a new array is storage, which also takes
    /// what code writes into it, such as a symbol pushed into the keys from `Object.keys`.
    pub(super) fn fresh_array(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) -> Result<Ty> {
        match self.types.kind(ty) {
            TyKind::Array(element) => self.array_storage(inst, expr, element),
            _ => Ok(ty),
        }
    }

    pub(super) fn eval_array_spread(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        items: &'h [perry_hir::ir::ArrayElement],
    ) -> Result<Ty> {
        let (mut joined, mut has_bottom) = (Ty::BOTTOM, false);
        let mut functions = Vec::new();
        for item in items {
            let t = match item {
                perry_hir::ir::ArrayElement::Expr(e) => {
                    let v = self.eval_expr(s, e)?;
                    if self.types.has_func(v) {
                        functions.push((e, v, false));
                    }
                    has_bottom |= v == Ty::BOTTOM;
                    v
                }
                perry_hir::ir::ArrayElement::Hole => Ty::VOID,
                perry_hir::ir::ArrayElement::Spread(Expr::Array(elems, _)) if elems.is_empty() => {
                    Ty::NEVER
                }
                perry_hir::ir::ArrayElement::Spread(e) => {
                    let input = self.eval_expr(s, e)?;
                    let input = self.tuple_elements(s.inst, e, input);
                    let src = self.resolve_cell_read(s.inst, input);
                    if src == Ty::BOTTOM {
                        has_bottom = true;
                        Ty::BOTTOM
                    } else {
                        let element = self
                            .iterated_element_of(s.inst, src, e)?
                            .unwrap_or(Ty::OPEN);
                        if self.types.has_func(element) {
                            functions.push((e, input, true));
                        }
                        element
                    }
                }
            };
            joined = self.join_values(joined, t);
        }
        if has_bottom {
            return Ok(Ty::BOTTOM);
        }
        let (inner, abs) = self.types.strip_nullish(joined);
        if inner == Ty::VOID && abs.is_some_and(Absence::admits_null) {
            joined = self.types.with_absences(Ty::NUMBER, abs);
        }
        if self.types.has_func(joined) {
            let array = self.array_storage(s.inst, expr, joined)?;
            for (value, ty, spread) in functions {
                self.push_argument(s.inst, array, value, ty, spread)?;
            }
            return Ok(array);
        }
        if self.types.contains_func(joined) {
            return Ok(self.types.array(joined));
        }
        self.tracked_array_storage(s.inst, expr, joined)
    }
}
