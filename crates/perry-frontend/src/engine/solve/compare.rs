//! Comparisons and type tests: `typeof`, `Array.isArray`, `instanceof` and equality.
use super::*;
use crate::narrowing::{Discriminant, Path};

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_typeof(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        operand: &'h Expr,
    ) -> Result<Ty> {
        // A function operand can become dynamic in a later pass, which retires the resolution.
        self.clear_site(s.inst, expr);
        let op_ty = if let Some(reference) = hir_compat::Reference::of(operand)
            && matches!(reference.access, hir_compat::Access::Read)
            && matches!(reference.object, Expr::GlobalGet(0))
            && self.index.builtin(operand).is_none()
            && !hir_compat::global_receiver(operand)
        {
            self.facts.flags.uses_global_this = true;
            self.eval_member(s, operand, reference)?
        } else {
            self.eval_expr(s, operand)?
        };
        // A typeof probe can ask for a property absent from the known prototype.
        if op_ty == Ty::OPEN && matches!(operand, Expr::PropertyGet { .. }) {
            self.record_site(s.inst, operand, SiteResolution::DynamicMember(None));
            return Ok(Ty::STRING);
        }
        if op_ty != Ty::BOTTOM && self.types.has_func(op_ty) {
            let has_nullish = self.types.strip_nullish(op_ty).1.is_some();
            self.record_site(
                s.inst,
                expr,
                SiteResolution::FuncTypeOf(has_nullish.then_some(op_ty)),
            );
        }
        let mut resolver = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types);
        let mut result = Ty::BOTTOM;
        for member in resolver.flatten(&[op_ty], 0) {
            let Some(tag) = resolver.typeof_tag(member) else {
                result = Ty::STRING;
                break;
            };
            let tag = resolver.types.literal(self.ctx, tag);
            result = resolver.types.join(result, tag);
        }
        Ok(result)
    }

    pub(super) fn narrow_typeof(&mut self, ty: Ty, path: &Path<'h>) -> Ty {
        let guards = self.guards.tags(path, Discriminant::TypeOf);
        if guards.clone().next().is_none() {
            return ty;
        }
        if ty == Ty::DYNAMIC || self.types.caught_reason(ty).is_some() {
            return guards
                .filter(|&(_, equal)| equal)
                .find_map(|(tag, _)| match tag {
                    "string" => Some(Ty::STRING),
                    "number" => Some(Ty::NUMBER),
                    "boolean" => Some(Ty::BOOLEAN),
                    "bigint" => Some(Ty::BIGINT),
                    _ => None,
                })
                .unwrap_or(ty);
        }
        let mut resolver = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types);
        let mut members = resolver.flatten(&[ty], 0);
        let original = members.len();
        members.retain(|&member| {
            resolver
                .typeof_tag(member)
                .is_none_or(|tag| guards.clone().all(|(guard, equal)| (tag == guard) == equal))
        });
        if members.len() == original {
            ty
        } else {
            resolver.types.union(&members)
        }
    }

    /// `Array.isArray(value)`, `isUint8Array(value)` or `value instanceof class` at `expr` for
    /// the built-in `class`, folded where the types decide it.
    pub(super) fn eval_brand_test(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        value: &'h Expr,
        class: &str,
    ) -> Result<Ty> {
        self.clear_site(s.inst, expr);
        let ty = self.eval_expr(s, value)?;
        Ok(match self.types.instance_test(self.ctx, ty, class) {
            Some(known) => {
                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                self.types.boolean_literal(known)
            }
            None => Ty::BOOLEAN,
        })
    }

    /// The present alternative of an optional, statically known class with a native prototype.
    fn optional_native_class(
        &mut self,
        inst: InstanceId,
        ty: Ty,
    ) -> Option<(Ty, &'h str, Absence)> {
        let (present, absent) = self.types.strip_nullish(ty);
        let absent = absent?;
        let TyKind::ClassInst(id) = self.types.kind(present) else {
            return None;
        };
        let instance = &self.class_insts[id];
        let info = self.index.class(instance.class);
        if info.hierarchy || self.reflective_instance(inst, id) {
            return None;
        }
        Some((present, info.declaration.name.as_str(), absent))
    }

    pub(super) fn narrow_instance_test(&mut self, inst: InstanceId, ty: Ty, path: &Path<'h>) -> Ty {
        if self
            .guards
            .tags(path, Discriminant::InstanceOf)
            .next()
            .is_none()
        {
            return ty;
        }
        let Some((present, class, absent)) = self.optional_native_class(inst, ty) else {
            return ty;
        };
        match self
            .guards
            .tags(path, Discriminant::InstanceOf)
            .find(|&(guard, _)| guard == class)
        {
            Some((_, true)) => present,
            Some((_, false)) => match absent {
                Absence::Null => Ty::NULL,
                Absence::Undefined => Ty::VOID,
                Absence::Both => self.types.join(Ty::NULL, Ty::VOID),
            },
            None => ty,
        }
    }

    pub(super) fn narrow_array(&mut self, ty: Ty, truth: bool) -> Ty {
        let mut resolver = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types);
        let alternatives = resolver.flatten(&[ty], 0);
        let mut narrowed = Ty::BOTTOM;
        for member in alternatives {
            let layout = resolver.structure(member).unwrap_or(member);
            match resolver.types.instance_test(self.ctx, layout, "Array") {
                Some(is_array) if is_array != truth => continue,
                Some(true) => narrowed = resolver.types.join(narrowed, layout),
                _ => narrowed = resolver.types.join(narrowed, member),
            }
        }
        narrowed
    }

    /// `value instanceof C` for the class named `class`: lowering tests a built-in class by its
    /// name and reads the binding `binding` of a source class only.
    pub(super) fn eval_instance_of(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        value: &'h Expr,
        class: &str,
        binding: Option<&'h Expr>,
    ) -> Result<Ty> {
        self.clear_site(s.inst, expr);
        let value = self.eval_expr(s, value)?;
        // A class that a value holds, such as one that a block or a call makes each time it
        // runs: lowering tests the dynamic value's prototype chain for its `prototype`.
        if let Some(binding) = binding {
            let holder = self.eval_expr(s, binding)?;
            self.require_shared(Runtime::OrdinaryInstanceOf)?;
            self.make_dynamic(holder);
            self.make_dynamic(value);
            for &alternative in self.types.alternatives(&value) {
                if let TyKind::ClassInst(id) = self.types.kind(alternative) {
                    self.facts
                        .escape_constructor(self.index, self.class_insts[id].class);
                }
            }
            return Ok(Ty::BOOLEAN);
        }
        if self.types.has_func(value) {
            self.make_dynamic(value);
        }
        if !self.may_be_object(value) {
            return Ok(self.types.boolean_literal(false));
        }
        let named = |c: &crate::engine::boundary::ClassInfo<'_>| c.declaration.name == class;
        if !self.index.classes.values().any(named) {
            let Some(known) = self.types.instance_test(self.ctx, value, class) else {
                return Ok(Ty::BOOLEAN);
            };
            self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
            return Ok(self.types.boolean_literal(known));
        }
        let (present, _) = self.types.strip_nullish(value);
        if self.types.closed_record(present).is_some()
            || self
                .optional_native_class(s.inst, value)
                .is_some_and(|(_, name, _)| name != class)
        {
            self.record_site(s.inst, expr, SiteResolution::FoldBool(false));
            return Ok(self.types.boolean_literal(false));
        }
        Ok(match self.types.kind(value) {
            TyKind::ClassInst(id) => {
                let declared = self.index.class(self.class_insts[id].class);
                self.types.boolean_literal(named(declared))
            }
            _ => Ty::BOOLEAN,
        })
    }

    pub(super) fn eval_private(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        name: hir_compat::PrivateName<'h>,
        object: &'h Expr,
    ) -> Result<Ty> {
        self.clear_site(s.inst, expr);
        let value = self.eval_expr(s, object)?;
        if value == Ty::BOTTOM {
            return Ok(value);
        }
        let id = name.owner;
        let info =
            self.index.classes.get(&id).ok_or_else(|| {
                perry_wit_diagnostics::internal!("private name of an unknown class")
            })?;
        let check = matches!(expr, Expr::PrivateBrandCheck { .. });
        // A derived class can install its private names on any object returned by super().
        if !name.is_static
            && !info.per_evaluation
            && let TyKind::ClassInst(instance) = self.types.kind(value)
            && self.class_insts[instance].class == id
            && !self.reflective_instance(s.inst, instance)
        {
            if check && (!name.field() || info.direct_constructor) {
                self.record_site(s.inst, expr, SiteResolution::FoldBool(true));
                return Ok(self.types.boolean_literal(true));
            }
            if name.field() {
                self.record_site(s.inst, expr, SiteResolution::NativeSlot);
                return Ok(if check { Ty::BOOLEAN } else { value });
            }
        }
        if !name.field() {
            let read = if check {
                MemberRead::Presence
            } else {
                MemberRead::Exact
            };
            for &(member, template) in &info.members {
                if member.name == name.text {
                    self.template_uses[template].observe(s.inst, read);
                }
            }
        }
        if name.is_static {
            self.facts.escape_constructor(self.index, id);
        }
        self.read_dynamic(s.inst, object, value);
        Ok(if check { Ty::BOOLEAN } else { Ty::DYNAMIC })
    }

    pub(super) fn eval_compare(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        op: CompareOp,
        left: &'h Expr,
        right: &'h Expr,
    ) -> Result<Ty> {
        let Some([l, r]) = self.eval_operator_inputs(s, expr, [left, right])? else {
            return Ok(Ty::NEVER);
        };
        if matches!(
            op,
            CompareOp::Lt | CompareOp::Le | CompareOp::Gt | CompareOp::Ge
        ) {
            return self.eval_operator(s.inst, expr, [l, r], "number", |solver, [l, r]| {
                solver
                    .types
                    .compare_literals(op, l, r)
                    .map_or(Ty::BOOLEAN, |value| solver.types.boolean_literal(value))
            });
        }
        self.clear_site(s.inst, expr);
        // A parameter has passed through its binding conversion. An unchecked
        // property read can still yield undefined outside its inferred type.
        let comparison = match (left, right) {
            (Expr::LocalGet(id), Expr::Null | Expr::Undefined) => Some((*id, l, r)),
            (Expr::Null | Expr::Undefined, Expr::LocalGet(id)) => Some((*id, r, l)),
            _ => None,
        };
        let decided = if let Some((id, ty, literal)) = comparison
            && let Some(state) = literal.absence()
            && self
                .index
                .locals
                .row(id)
                .is_some_and(|local| local.flags.contains(LocalFlags::PARAM))
        {
            let state = if matches!(op, CompareOp::LooseEq | CompareOp::LooseNe) {
                Absence::Both
            } else {
                state
            };
            let mut resolver =
                crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types);
            let alternatives = resolver.flatten(&[ty], 0);
            !alternatives.is_empty()
                && alternatives
                    .into_iter()
                    .all(|member| !resolver.types.may_be_absent(member, state))
        } else {
            false
        };
        if decided {
            let unequal = matches!(op, CompareOp::Ne | CompareOp::LooseNe);
            self.record_site(s.inst, expr, SiteResolution::FoldBool(unequal));
            return Ok(self.types.boolean_literal(unequal));
        }
        if let Some(truth) = self.types.compare_literals(op, l, r) {
            return Ok(self.types.boolean_literal(truth));
        }
        if l != Ty::BOTTOM && r != Ty::BOTTOM && (self.types.has_func(l) || self.types.has_func(r))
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
                unidentified
                    .retain(|&template| !self.facts.query(s.inst, Flag::Identity(template)));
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
                self.read_dynamic(s.inst, left, l);
                self.read_dynamic(s.inst, right, r);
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
