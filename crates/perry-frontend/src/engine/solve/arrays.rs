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
            && matches!(self.types.kind(*source), TyKind::Cell { kind, .. } if kind.is_array())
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

    pub(super) fn eval_array_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        elements: &'h [Expr],
    ) -> Result<Ty> {
        self.array_literal(s, expr, elements, false)
    }

    /// The array literal `expr`. As `storage`, it is an array whose element also takes what
    /// code writes into it later, as a binding of a bare `any[]` holds.
    pub(super) fn array_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        elements: &'h [Expr],
        storage: bool,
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
            && !storage
            && self.types.strip_nullish(*a).0 != self.types.strip_nullish(*b).0
            && !self.types.is_open(*a)
            && !self.types.is_open(*b)
            && !(self.types.has_func(*a) && self.types.has_func(*b))
        {
            return Ok(self.types.tuple(&[*a, *b]));
        }
        let joined = elem_tys
            .iter()
            .copied()
            .fold(Ty::BOTTOM, |acc, t| self.types.join(acc, t));
        let joined = self.escaping_type(s.inst, joined);
        if storage || self.types.has_func(joined) || joined == Ty::DYNAMIC {
            let array = self.array_storage(s.inst, expr, joined)?;
            self.coerce_array_write(s.inst, array, elements, &elem_tys);
            return Ok(array);
        }
        Ok(self.types.array(joined))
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
                    let src = self.resolve_cell_read(s.inst, input);
                    if src == Ty::BOTTOM {
                        has_bottom = true;
                        Ty::BOTTOM
                    } else {
                        let element = self.iterated_element_of(s.inst, src)?.unwrap_or(Ty::OPEN);
                        if self.types.has_func(element) {
                            functions.push((e, input, true));
                        }
                        element
                    }
                }
            };
            joined = self.types.join(joined, t);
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
        let array = self.types.array(joined);
        self.record_site(s.inst, expr, SiteResolution::TypedArray(array));
        Ok(array)
    }

    pub(super) fn eval_array_from(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        source: &'h Expr,
    ) -> Result<Ty> {
        let input = self.eval_expr(s, source)?;
        let src = self.resolve_cell_read(s.inst, input);
        if src == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        let src_def = self.types.strip_nullish(src).0;
        let is_array_like = self.object_props_of(src_def).is_some_and(|props| {
            props
                .iter()
                .any(|p| self.types.name_str(p.name) == "length")
        }) || matches!(source, Expr::Object(p) if p.iter().any(|(k, _)| k == "length"));
        if is_array_like {
            let needs_hook = self.object_props_of(src_def).is_none_or(|props| {
                props
                    .iter()
                    .find(|p| self.types.name_str(p.name) == "length")
                    .is_none_or(|p| self.may_invoke_to_primitive(p.ty))
            });
            if needs_hook {
                self.reflective_call(s.inst, Runtime::ToPrimitive, None)?;
            }
            return Ok(self.types.array(Ty::OPEN));
        }
        Ok(match self.iterated_element_of(s.inst, src)? {
            Some(element) if self.types.has_func(element) => {
                let array = self.array_storage(s.inst, expr, element)?;
                self.share_element_layouts(&[array, input]);
                array
            }
            Some(element) => self.types.array(element),
            None => Ty::OPEN,
        })
    }
}
