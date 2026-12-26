//! Infer element types and callable layouts for array construction.
use super::*;

impl<'h> Solver<'h, '_> {
    /// Native arrays with compatible element layouts can copy their slots, including holes.
    pub(super) fn matching_array_layouts(&mut self, sources: &[Ty]) -> Option<bool> {
        if let [source] = sources
            && matches!(self.types.layout(*source), Some(Layout::Array(_)))
        {
            return Some(true);
        }
        let mut element = None;
        for &source in sources {
            let source = self.settled(source);
            if source == Ty::BOTTOM {
                return None;
            }
            let Some(Layout::Array(next)) = self.types.layout(source) else {
                return Some(false);
            };
            if next != *element.get_or_insert(next) {
                return Some(false);
            }
        }
        Some(element.is_some())
    }

    pub(super) fn array_context(&mut self, array: Ty) -> Option<Ty> {
        let declared = self.declared_type(array);
        self.types.listed(declared)
    }

    pub(super) fn declared_type(&mut self, ty: Ty) -> Ty {
        match self.types.form(ty) {
            TyKind::At(_) => self.types.annotation(ty),
            TyKind::Union(_) => self.map_children(ty, Self::declared_type),
            _ => ty,
        }
    }

    pub(super) fn tuple_literal(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        items: &'h [Expr],
        expected: Option<crate::engine::types::TypeListId>,
    ) -> Result<Ty> {
        let mut slots = Vec::with_capacity(items.len());
        let boxed = self.array_reconfigured(s.inst, expr);
        for (i, item) in items.iter().enumerate() {
            let slot = expected.map(|fields| self.types.ty_slice(fields)[i]);
            let ty = self.eval_expected(s, item, slot)?;
            if ty == Ty::BOTTOM {
                return Ok(Ty::BOTTOM);
            }
            self.mark_escaping_env(ty);
            if boxed {
                self.make_dynamic(ty);
                self.record_coercion(s.inst, item, ty, Ty::DYNAMIC);
            }
            slots.push(slot.map_or(ty, |slot| self.stored_layout(slot, ty)));
        }
        if boxed {
            return Ok(self.array_object(s.inst, expr));
        }
        let slots = self.types.type_list(&slots);
        let ty = self.constructed(s.inst, expr, Layout::Tuple(slots))?;
        if let Some(Layout::Tuple(fields)) = self.types.layout(ty) {
            for (i, item) in items.iter().enumerate() {
                let slot = self.types.ty_slice(fields)[i];
                self.record_coercion(s.inst, item, self.operand(item).ty, slot);
            }
        }
        self.record_site(s.inst, expr, SiteResolution::ResultType(ty));
        Ok(ty)
    }

    pub(super) fn dynamic_array_site(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        items: &[Expr],
        tys: &[Ty],
    ) -> Ty {
        for (item, &ty) in items.iter().zip(tys) {
            self.mark_escaping_env(ty);
            self.make_dynamic(ty);
            self.record_coercion(inst, item, ty, Ty::DYNAMIC);
        }
        self.array_object(inst, expr)
    }

    pub(super) fn array_literal(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        elements: &'h [Expr],
        expected: Option<Ty>,
    ) -> Result<Ty> {
        let expected = expected.map(|ty| self.declared_type(ty));
        let element = match expected.map(|ty| self.types.kind(ty)) {
            Some(TyKind::Layout(Layout::Tuple(fields)))
                if elements.len() == self.types.ty_slice(fields).len() =>
            {
                return self.tuple_literal(s, expr, elements, Some(fields));
            }
            Some(TyKind::Layout(Layout::Array(item))) if item != Ty::OPEN => Some(item),
            _ => None,
        };
        let elem_tys = (elements.iter())
            .map(|value| self.eval_expected(s, value, element))
            .collect::<Result<Vec<_>>>()?;
        if elem_tys.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        if self.array_reconfigured(s.inst, expr) {
            return Ok(self.dynamic_array_site(s.inst, expr, elements, &elem_tys));
        }
        for &et in &elem_tys {
            self.mark_escaping_env(et);
        }
        let array = self.created_array(s.inst, expr, Ty::BOTTOM)?;
        self.push_values(s.inst, array, elements, &elem_tys);
        Ok(array)
    }

    /// The result of type `ty` of the built-in `expr`: a new array is storage, which also takes
    /// what code writes into it, such as a symbol pushed into the keys from `Object.keys`.
    pub(super) fn fresh_array(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) -> Result<Ty> {
        let (present, absence) = self.types.strip_nullish(ty);
        let Some(Layout::Array(element)) = self.types.layout(present) else {
            return Ok(ty);
        };
        let array = self.created_array(inst, expr, element)?;
        Ok(self.types.with_absences(array, absence))
    }

    pub(super) fn eval_array_spread(
        &mut self,
        s: &mut EvalState,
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
                    v
                }
                perry_hir::ir::ArrayElement::Hole => Ty::VOID,
                perry_hir::ir::ArrayElement::Spread(Expr::Array(elems, _)) if elems.is_empty() => {
                    Ty::NEVER
                }
                perry_hir::ir::ArrayElement::Spread(e) => {
                    let input = self.eval_expr(s, e)?;
                    let input = self.as_list(input);
                    let element = self.items_of(s.inst, input, e)?.unwrap_or(Ty::OPEN);
                    if self.types.has_func(element) {
                        functions.push((e, input, true));
                    }
                    element
                }
            };
            has_bottom |= t == Ty::BOTTOM;
            joined = self.types.join(joined, t);
        }
        if has_bottom {
            return Ok(Ty::BOTTOM);
        }
        if self.array_reconfigured(s.inst, expr) {
            self.mark_escaping_env(joined);
            self.make_dynamic(joined);
            for item in items {
                if let perry_hir::ir::ArrayElement::Expr(e) = item {
                    let ty = self.operand(e).ty;
                    self.record_coercion(s.inst, e, ty, Ty::DYNAMIC);
                }
            }
            return Ok(self.array_object(s.inst, expr));
        }
        if self.types.has_func(joined) {
            let array = self.created_array(s.inst, expr, joined)?;
            for (value, ty, spread) in functions {
                self.push_argument(s.inst, array, value, ty, spread)?;
            }
            return Ok(array);
        }
        self.created_array(s.inst, expr, joined)
    }
}
