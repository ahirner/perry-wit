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

    /// Evaluate an array literal in a declared tuple context without flattening its slots into a
    /// homogeneous array.
    pub(super) fn eval_tuple_literal(
        &mut self,
        s: &mut EvalState<'h>,
        elements: &'h [Expr],
        expected: crate::engine::types::TypeListId,
    ) -> Result<Ty> {
        let mut elem_tys = Vec::with_capacity(elements.len());
        for (i, item) in elements.iter().enumerate() {
            let slot = self.types.ty_slice(expected)[i];
            let ty = match (item, self.types.kind(slot)) {
                (Expr::Array(sub, _), TyKind::Tuple(sub_expected))
                    if sub.len() == self.types.ty_slice(sub_expected).len() =>
                {
                    self.eval_tuple_literal(s, sub, sub_expected)?
                }
                _ => self.eval_expr(s, item)?,
            };
            if ty == Ty::BOTTOM {
                return Ok(Ty::BOTTOM);
            }
            self.mark_escaping_env(ty);
            elem_tys.push(ty);
        }
        Ok(self.types.tuple(&elem_tys))
    }

    pub(super) fn eval_array_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        elements: &'h [Expr],
    ) -> Result<Ty> {
        self.array_literal(s, expr, elements, false, true)
    }

    /// Evaluate an array literal in a declared `T[]` context so a 2-element literal such as
    /// `[undefined, 7]` stays a tracked homogeneous array instead of becoming a 2-tuple.
    pub(super) fn eval_typed_array_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        elements: &'h [Expr],
    ) -> Result<Ty> {
        self.array_literal(s, expr, elements, false, false)
    }

    /// The array literal `expr`. As `storage`, it is an array whose element also takes what
    /// code writes into it later, as a binding of a bare `any[]` holds.
    pub(super) fn array_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        elements: &'h [Expr],
        storage: bool,
        allow_tuple: bool,
    ) -> Result<Ty> {
        if elements.is_empty() {
            return self.alloc_expr_cell(s.inst, expr, CellKind::Array);
        }
        let elem_tys = self.eval_args(s, elements)?;
        if elem_tys.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        for &et in &elem_tys {
            self.mark_escaping_env(et);
        }
        if let [a, b] = elem_tys.as_slice()
            && allow_tuple
            && !storage
            && !self.types.is_open(*a)
            && !self.types.is_open(*b)
            && !(self.types.has_func(*a) && self.types.has_func(*b))
        {
            let left = self.resolve_storage_layout(s.inst, *a, &mut Vec::new());
            let right = self.resolve_storage_layout(s.inst, *b, &mut Vec::new());
            if self.types.strip_nullish(left).0 != self.types.strip_nullish(right).0 {
                return Ok(self.types.tuple(&[*a, *b]));
            }
        }
        let joined = elem_tys
            .iter()
            .copied()
            .fold(Ty::BOTTOM, |acc, t| self.join_values(acc, t));
        let joined = self.escaping_type(s.inst, joined);
        if storage || self.types.has_func(joined) || joined == Ty::DYNAMIC {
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

    /// Recursively erase array storage locations into their current resolved array element shapes
    /// when deciding whether a 2-element literal is homogeneous or a tuple.
    fn resolve_storage_layout(
        &mut self,
        inst: InstanceId,
        ty: Ty,
        visiting: &mut Vec<LocId>,
    ) -> Ty {
        use crate::engine::types::TypeContext;
        if let Some(loc) = self.types.array_storage_loc(ty) {
            let (root, _) = self.facts.resolve(loc);
            if visiting.contains(&root) {
                return ty;
            }
            let elem = self.read_loc(loc, inst);
            if elem == Ty::BOTTOM {
                return ty;
            }
            visiting.push(root);
            let elem = self.resolve_storage_layout(inst, elem, visiting);
            visiting.pop();
            return self.types.array(elem);
        }
        let Ok(rebuilt) = self.try_map_children(ty, |solver, child| {
            Ok::<_, std::convert::Infallible>(solver.resolve_storage_layout(inst, child, visiting))
        });
        rebuilt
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
