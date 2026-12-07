//! Comparisons and type tests: `typeof`, `Array.isArray`, `instanceof` and equality.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_typeof(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        operand: &'h Expr,
    ) -> Result<Ty> {
        let op_ty = if let Expr::PropertyGet {
            object,
            property,
            byte_offset,
            ..
        } = operand
            && matches!(object.as_ref(), Expr::GlobalGet(0))
            && self.index.builtin(operand).is_none()
            && !hir_compat::global_receiver(operand)
        {
            self.facts.uses_global_this = true;
            self.clear_site(s.inst, operand);
            self.eval_property_get(s, operand, object, property, *byte_offset)?
        } else {
            self.eval_expr(s, operand)?
        };
        if op_ty != Ty::BOTTOM && self.types.has_func(op_ty) {
            let has_nullish = self.types.strip_nullish(op_ty).1.is_some();
            self.record_site(
                s.inst,
                expr,
                SiteResolution::FuncTypeOf(has_nullish.then_some(op_ty)),
            );
        }
        let result = self.types.typeof_result(self.ctx, op_ty);
        Ok(
            if s.absent_element
                .is_some_and(|read| std::ptr::eq(read, operand))
            {
                let undefined = self.types.literal(self.ctx, "undefined");
                self.types.join(result, undefined)
            } else {
                result
            },
        )
    }

    pub(super) fn eval_is_array(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        value: &'h Expr,
    ) -> Result<Ty> {
        let ty = self.eval_expr(s, value)?;
        Ok(match self.types.is_array_test(self.ctx, ty) {
            Some(known) => {
                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                self.types.boolean_literal(known)
            }
            None => Ty::BOOLEAN,
        })
    }

    /// `value instanceof C` for the class named `class`: lowering tests a built-in class by its
    /// name and reads the binding `binding` of a source class only.
    pub(super) fn eval_instance_of(
        &mut self,
        s: &mut EvalState<'h>,
        value: &'h Expr,
        class: &str,
        binding: Option<&'h Expr>,
    ) -> Result<Ty> {
        let value = self.eval_expr(s, value)?;
        if let Some(binding) = binding.filter(|binding| hir_compat::global_name(binding).is_none())
        {
            self.eval_expr(s, binding)?;
        }
        // As lowering decides, so that a test selects one branch: no value reaches a test of a
        // value without type, a primitive, `null` and `undefined` are instances of nothing, an
        // instance of a static class is an instance of exactly its class, and a plain object of
        // no class.
        let primitive = |kind| {
            matches!(
                kind,
                TyKind::Bottom
                    | TyKind::Never
                    | TyKind::Void
                    | TyKind::Null
                    | TyKind::Number
                    | TyKind::Int32
                    | TyKind::Integer(_)
                    | TyKind::NumberLiteral(_)
                    | TyKind::String
                    | TyKind::Literal(_)
                    | TyKind::Boolean
                    | TyKind::BooleanLiteral(_)
                    | TyKind::BigInt
            )
        };
        let alternatives = self.types.alternatives(&value);
        if alternatives
            .iter()
            .all(|&alt| primitive(self.types.kind(alt)))
        {
            return Ok(self.types.boolean_literal(false));
        }
        let class = |c: &crate::engine::boundary::ClassInfo<'_>| c.declaration.name == class;
        if !self.index.classes.values().any(class) {
            return Ok(Ty::BOOLEAN);
        }
        Ok(match self.types.kind(value) {
            TyKind::ClassInst(id) => {
                let declared = self.index.class(self.class_insts[id].class);
                self.types.boolean_literal(class(declared))
            }
            _ if self.types.closed_record(value).is_some() => self.types.boolean_literal(false),
            _ => Ty::BOOLEAN,
        })
    }

    pub(super) fn eval_compare(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        op: CompareOp,
        left: &'h Expr,
        right: &'h Expr,
    ) -> Result<Ty> {
        let (l, r) = (self.eval_expr(s, left)?, self.eval_expr(s, right)?);
        if (self.may_invoke_to_primitive(l) || self.may_invoke_to_primitive(r))
            && !matches!(op, CompareOp::Eq | CompareOp::Ne)
        {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        self.clear_site(s.inst, expr);
        let l = self.literal_type(left).unwrap_or(l);
        let r = self.literal_type(right).unwrap_or(r);
        // An unchecked index read may still produce `undefined`: keep those tests.
        let undefined_test = matches!(
            (left, right),
            (Expr::TypeOf(_), Expr::String(tag)) | (Expr::String(tag), Expr::TypeOf(_))
                if tag == "undefined"
        );
        if !undefined_test && let Some(truth) = self.types.compare_literals(op, l, r) {
            return Ok(self.types.boolean_literal(truth));
        }
        if matches!(
            op,
            CompareOp::Eq | CompareOp::Ne | CompareOp::LooseEq | CompareOp::LooseNe
        ) && l != Ty::BOTTOM
            && r != Ty::BOTTOM
            && (self.types.has_func(l) || self.types.has_func(r))
        {
            if let (TyKind::Func(a), TyKind::Func(b)) = (self.types.kind(l), self.types.kind(r))
                && (a.template != b.template
                    || !matches!(self.index.view(a.template).kind, TemplateKind::Closure(_)))
            {
                self.record_site(
                    s.inst,
                    expr,
                    SiteResolution::FoldBool(
                        (a == b) == matches!(op, CompareOp::Eq | CompareOp::LooseEq),
                    ),
                );
            } else if self.types.is_function_set(l) && self.types.is_function_set(r) {
                // After identification no value holds the identity without environment.
                let mut unidentified = self.unidentified_closures(l, r);
                unidentified.retain(|&template| !self.is_identified(template, s.inst));
                if unidentified.is_empty() {
                    // Lowering compares the functions and their environments, so both
                    // operands need runtime values in one tagged set.
                    self.mark_escaping_env(l);
                    self.mark_escaping_env(r);
                    let joined = self.types.union(&[l, r]);
                    self.record_coercion(s.inst, left, l, joined);
                    self.record_coercion(s.inst, right, r, joined);
                    let held: Vec<_> = self.types.func_members(&r).collect();
                    let shared: Vec<Ty> = (self.types.alternatives(&l).iter().copied())
                        .filter(|&member| {
                            matches!(self.types.kind(member),
                                TyKind::Func(identity) if held.contains(&identity))
                        })
                        .collect();
                    let shared = self.types.union(&shared);
                    self.record_site(
                        s.inst,
                        expr,
                        SiteResolution::FunctionEquality { ty: joined, shared },
                    );
                } else {
                    // The operands change once each evaluation has an environment.
                    for template in unidentified {
                        self.identify(template);
                    }
                }
            } else if !matches!(l, Ty::NULL | Ty::VOID) && !matches!(r, Ty::NULL | Ty::VOID) {
                self.record_coercion(s.inst, left, l, Ty::DYNAMIC);
                self.record_coercion(s.inst, right, r, Ty::DYNAMIC);
            }
        }
        Ok(Ty::BOOLEAN)
    }

    /// The closure templates that strict equality between the function sets `l` and `r` cannot
    /// tell apart: an identity without an environment on both sides.
    fn unidentified_closures(&self, l: Ty, r: Ty) -> Vec<TemplateId> {
        self.types
            .alternatives(&l)
            .iter()
            .filter_map(|&member| match self.types.kind(member) {
                TyKind::Func(identity)
                    if matches!(
                        self.index.view(identity.template).kind,
                        TemplateKind::Closure(_)
                    ) && self
                        .types
                        .is_zero_sized_func(member, &self.index.capture_free_templates)
                        && self.types.func_members(&r).any(|other| other == identity) =>
                {
                    Some(identity.template)
                }
                _ => None,
            })
            .collect()
    }
}
