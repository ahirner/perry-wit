//! Infer element types and callable layouts for array construction.
use super::*;

impl<'h> Solver<'h, '_> {
    pub(super) fn bound_loop_index(
        &mut self,
        inst: InstanceId,
        stmt: &'h Stmt,
        init: Option<&Stmt>,
        condition: Option<&Expr>,
        step: Option<&Expr>,
        body: &[Stmt],
    ) {
        if let Some(Expr::Compare {
            op: op @ (CompareOp::Lt | CompareOp::Le),
            left,
            right,
            ..
        }) = condition
            && let Expr::LocalGet(id) = **left
            && matches!(
                self.types.widened(self.operand(left).ty),
                Ty::NUMBER | Ty::INT32
            )
        {
            if let Expr::PropertyGet {
                object, property, ..
            } = &**right
                && property == "length"
                && *op == CompareOp::Lt
                && let Some(base) = self.index.expressions.index(object)
            {
                self.guards.bound_index(id, IndexBound::Length(base));
            } else if matches!(
                **right,
                Expr::LocalGet(_) | Expr::Integer(_) | Expr::Number(_)
            ) && matches!(
                self.types.widened(self.operand(right).ty),
                Ty::NUMBER | Ty::INT32
            ) {
                let limit = self
                    .array_position(right, self.operand(right).ty)
                    .and_then(|limit| limit.checked_add(u32::from(*op == CompareOp::Le)));
                let counter = if hir_compat::is_dense_fill(id, init, step, body) {
                    Counter::Fill
                } else if let Some((local, start)) = init.and_then(hir_compat::definition)
                    && local == id
                    && self.is_whole(start, None)
                    && let Some(step) = step
                    && self.is_whole(step, Some(id))
                    && self.only_step_assigns(inst, stmt, id, step)
                {
                    Counter::Index
                } else {
                    Counter::Number
                };
                if let Some(bound) = IndexBound::of_counter(counter, limit) {
                    self.guards.bound_index(id, bound);
                }
            }
        } else if let Some(iteration) = self.index.locals.for_of(init)
            && let Expr::Array(items, _) = iteration.source
            && self
                .types
                .kind(self.operand(iteration.source).ty)
                .is_array()
            && items
                .iter()
                .all(|key| matches!(key, Expr::Integer(_) | Expr::Number(_)))
        {
            let positions = items.iter().map(hir_compat::tuple_position);
            let counter = if positions.clone().all(|position| position.is_some()) {
                Counter::Index
            } else {
                Counter::Number
            };
            let limit = positions.flatten().max().map_or(0, |last| last as u32 + 1);
            if let Some(bound) = IndexBound::of_items(counter, Some(limit)) {
                self.guards.bound_index(iteration.binding, bound);
            }
        }
    }

    /// Whether `expr` is a nonnegative integer, given that `counter` is one.
    fn is_whole(&self, expr: &Expr, counter: Option<LocalId>) -> bool {
        match expr {
            Expr::Update { id, op, .. } => *op == UpdateOp::Increment && counter == Some(*id),
            Expr::LocalSet(id, value) => counter == Some(*id) && self.is_whole(value, counter),
            Expr::Binary {
                op: BinaryOp::Add | BinaryOp::Mul,
                left,
                right,
                ..
            } => self.is_whole(left, counter) && self.is_whole(right, counter),
            Expr::LocalGet(id) if counter == Some(*id) => true,
            _ => {
                self.array_position(expr, self.operand(expr).ty).is_some()
                    || self.guards.index_bound(expr) == Some(IndexBound::Dense)
            }
        }
    }

    pub(super) fn array_position(&self, expr: &Expr, ty: Ty) -> Option<u32> {
        use activation::Key;
        hir_compat::tuple_position(expr)
            .map(|p| p as u32)
            .or_else(|| match self.key(ty) {
                Key::Number(n) => n,
                Key::IndexName(n) => Some(n),
                _ => None,
            })
    }

    pub(super) fn sparse_length(&self, expr: &Expr, ty: Ty) -> bool {
        self.types.alternatives(&ty).iter().any(|&item| {
            matches!(
                self.types.widened(item),
                Ty::NUMBER | Ty::INT32 | Ty::OPEN | Ty::DYNAMIC
            ) && !perry_mir::ArrayExtent::Length(self.array_position(expr, item)).dense()
        })
    }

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
            && let stored = self.facts.read_storage(reader, loc).1
            && self.types.contains_func(stored)
        {
            stored
        } else {
            element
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
            let mut stored = ty;
            if boxed {
                self.make_dynamic(ty);
                self.record_coercion(s.inst, item, ty, Ty::DYNAMIC);
            } else if let Some(slot) = slot {
                if self.types.has_func(slot) && self.types.has_func(ty) {
                    stored = self.types.join(slot, ty);
                }
                self.store_element(s.inst, item, ty, stored);
            }
            slots.push(stored);
        }
        if boxed {
            return Ok(self.array_object(s.inst, expr));
        }
        let ty = self.types.tuple(&slots);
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
        let (element, callable) = match expected.map(|ty| self.types.kind(ty)) {
            Some(TyKind::Tuple(fields)) if elements.len() == self.types.ty_slice(fields).len() => {
                return self.tuple_literal(s, expr, elements, Some(fields));
            }
            Some(TyKind::Array(item))
                if self.infers_callable_items(item) && !self.array_reconfigured(s.inst, expr) =>
            {
                let (site, loc, cell) = self.storage_site(s.inst, expr, CellKind::Array)?;
                site.resolution = Some(SiteResolution::TypedArray(cell));
                let array = self.types.tracked_array_ty(item, loc);
                (Some(self.array_context(s.inst, array, item)), Some(array))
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
        if self.array_reconfigured(s.inst, expr) {
            return Ok(self.dynamic_array_site(s.inst, expr, elements, &elem_tys));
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
        if element == Some(Ty::OPEN) {
            let array = self.alloc_expr_cell(s.inst, expr, CellKind::Array)?;
            self.infer_element_write(array, &[joined]);
            self.coerce_array_write(s.inst, array, elements, &elem_tys);
            return Ok(array);
        }
        if !self.types.has_func(joined) && self.types.contains_func(joined) {
            let array = self.types.array(joined);
            let (present, absence) = self.types.strip_nullish(joined);
            if absence.is_some() && present != Ty::NEVER {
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
            TyKind::Array(element) => self.tracked_array_storage(inst, expr, element),
            _ => Ok(ty),
        }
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
                    let input = self.tuple_elements(s.inst, e, input);
                    let src = self.resolve_cell_read(s.inst, input);
                    let element = self
                        .iteration_of(s.inst, src, e)?
                        .element()
                        .unwrap_or(Ty::OPEN);
                    if self.types.has_func(element) {
                        functions.push((e, input, true));
                    }
                    element
                }
            };
            has_bottom |= t == Ty::BOTTOM;
            joined = self.join_values(joined, t);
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
            let array = self.tracked_array_storage(s.inst, expr, joined)?;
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
