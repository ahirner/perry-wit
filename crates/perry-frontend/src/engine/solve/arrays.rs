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
            TyKind::Union(_) => TypeTable::map_children(self, ty, Self::declared_type),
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
        let mut expected = expected.map(|fields| self.types.items(fields));
        for item in items {
            let slot = (expected.as_mut().and_then(Iterator::next)).map(|slot| self.types[slot]);
            let ty = self.eval_expected(s, item, slot)?;
            if ty == Ty::BOTTOM {
                return Ok(Ty::BOTTOM);
            }
            self.mark_escaping_env(ty);
            slots.push(slot.map_or(ty, |slot| self.stored_layout(slot, ty)));
        }
        let slots = self.types.type_list(&slots);
        let ty = self.constructed(s.inst, expr, Layout::Tuple(slots))?;
        if let Some(Layout::Tuple(fields)) = self.types.layout(ty) {
            for (item, slot) in items.iter().zip(self.types.items(fields)) {
                self.record_coercion(s.inst, self.operand(item), self.types[slot]);
            }
        }
        self.record_site(s.inst, expr, SiteResolution::ResultType(ty));
        Ok(ty)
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
        self.filled_array(s.inst, expr, &elem_tys)
    }

    fn filled_array(&mut self, inst: InstanceId, expr: &Expr, elements: &[Ty]) -> Result<Ty> {
        if elements.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        for &element in elements {
            self.mark_escaping_env(element);
        }
        let array = self.created_array(inst, expr, Ty::BOTTOM)?;
        self.push_values(inst, array, elements);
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
        let mut elements = Vec::with_capacity(items.len());
        for item in items {
            elements.push(match item {
                perry_hir::ir::ArrayElement::Expr(e) => self.eval_expr(s, e)?,
                perry_hir::ir::ArrayElement::Hole => Ty::VOID,
                perry_hir::ir::ArrayElement::Spread(Expr::Array(elems, _)) if elems.is_empty() => {
                    Ty::NEVER
                }
                perry_hir::ir::ArrayElement::Spread(e) => {
                    let input = self.eval_expr(s, e)?;
                    let input = self.as_list(input);
                    self.items_of(s.inst, input, e)?
                }
            });
        }
        self.filled_array(s.inst, expr, &elements)
    }
}
