//! Comparisons and type tests: `typeof`, `Array.isArray`, `instanceof` and equality.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_typeof(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        operand: &'h Expr,
    ) -> Result<Ty> {
        // A function operand can become dynamic in a later pass, which retires the resolution.
        self.clear_site(s.inst, expr);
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
        Ok(if s.may_read_missing_element(operand) {
            let undefined = self.types.literal(self.ctx, "undefined");
            self.types.join(result, undefined)
        } else {
            result
        })
    }

    pub(super) fn narrow_typeof(
        &mut self,
        ty: Ty,
        guards: impl Iterator<Item = (&'h str, bool)> + Clone,
    ) -> Ty {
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
        s: &mut EvalState<'h>,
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

    pub(super) fn narrow_instance_test(
        &mut self,
        inst: InstanceId,
        ty: Ty,
        guards: impl Iterator<Item = (&'h str, bool)>,
    ) -> Ty {
        let mut guards = guards.peekable();
        if guards.peek().is_none() {
            return ty;
        }
        let Some((present, class, absent)) = self.optional_native_class(inst, ty) else {
            return ty;
        };
        match guards.find(|&(guard, _)| guard == class) {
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
        s: &mut EvalState<'h>,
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

    /// `#name in value` for the private name `name` of the class `class`. An instance of
    /// `class` or of a subclass holds a private method from the start, and a private field once
    /// the field's initializer has run, which code can observe unless the constructor only
    /// assigns its parameters. Only the class itself holds a static private name, and a plain
    /// object holds none. Where the types leave the test open, lowering tests the field slot of
    /// an instance, compares the value with the class, or tests the value, made dynamic, for the
    /// own member. A class that a function defines has new private names on each call, which
    /// no type tells apart, so there a dynamic value is no receiver.
    pub(super) fn eval_brand_check(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        value: &'h Expr,
        (class, name): (perry_hir::ir::ClassId, &str),
    ) -> Result<Ty> {
        #[derive(Clone, Copy, PartialEq)]
        enum Brand {
            Known(bool),
            Slot,
            Dynamic,
        }
        self.clear_site(s.inst, expr);
        let value = self.eval_expr(s, value)?;
        let id = ClassId(class);
        let info = (self.index.classes.get(&id))
            .ok_or_else(|| perry_wit_diagnostics::internal!("private name of an unknown class"))?;
        let is_static = info
            .declaration
            .static_fields
            .iter()
            .any(|f| f.name == name)
            || info.statics.iter().any(|&(member, _)| member == name);
        let key = perry_hir::private_names::private_value_key(class, name);
        let late = !info.direct_constructor && info.fields.iter().any(|(f, _)| f.name == key);
        let per_evaluation = info.per_evaluation;
        let mut outcomes = Vec::new();
        for alternative in self.types.alternatives(&value).to_vec() {
            outcomes.push(match self.types.kind(alternative) {
                TyKind::ClassConstructor(other) if is_static => Brand::Known(other == id),
                TyKind::ClassInst(_) if is_static => Brand::Known(false),
                TyKind::ClassInst(instance) => {
                    match (self.index.ancestry(self.class_insts[instance].class))
                        .any(|ancestor| self.index.class(ancestor).declaration.id == class)
                    {
                        true if late => Brand::Slot,
                        declares => Brand::Known(declares),
                    }
                }
                _ if self.types.closed_record(alternative).is_some() => Brand::Known(false),
                _ => Brand::Dynamic,
            });
        }
        let resolution = match outcomes.split_first() {
            Some((&Brand::Known(known), rest))
                if rest.iter().all(|&o| o == Brand::Known(known)) =>
            {
                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                return Ok(self.types.boolean_literal(known));
            }
            Some((Brand::Slot, [])) => SiteResolution::PrivateSlot,
            _ if per_evaluation && outcomes.contains(&Brand::Dynamic) => {
                return Err(Diagnostic::unsupported(format!(
                    "receiver of private name '{name}' must be an instance of its declaring class known at compile time, since a function defines the class"
                )));
            }
            _ if is_static => {
                let ctor = self.index.class(id).ctor;
                let args =
                    vec![Ty::DYNAMIC; ctor.map_or(0, |tid| self.index.view(tid).params.len())];
                let class = self.construct_class(id, &args, Vec::new(), 0, Some(s.inst))?;
                self.class_arm(class)?;
                let constructor = self.types.class_constructor(id);
                self.make_dynamic(constructor);
                self.make_dynamic(value);
                SiteResolution::IsClass(class)
            }
            _ => {
                self.make_dynamic(value);
                return Ok(Ty::BOOLEAN);
            }
        };
        self.record_site(s.inst, expr, resolution);
        Ok(Ty::BOOLEAN)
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
        // An ordering converts both operands with ToPrimitive, which can call their methods.
        let [l, r] = if matches!(
            op,
            CompareOp::Lt | CompareOp::Le | CompareOp::Gt | CompareOp::Ge
        ) {
            self.convert_operands(s.inst, expr, [l, r], "number")?
        } else {
            self.clear_site(s.inst, expr);
            [l, r]
        };
        let l = self.literal_type(left).unwrap_or(l);
        let r = self.literal_type(right).unwrap_or(r);
        // A parameter holds its argument converted to its storage type, even if that
        // parameter is a known function with no runtime slot.
        let present =
            |value, ty| self.unassigned_parameter(value) && self.types.never_absent(self.ctx, ty);
        let decided = match (left, right) {
            (Expr::Null | Expr::Undefined, value) => present(value, r),
            (value, Expr::Null | Expr::Undefined) => present(value, l),
            _ => false,
        };
        if decided
            && !matches!(
                op,
                CompareOp::Lt | CompareOp::Le | CompareOp::Gt | CompareOp::Ge
            )
        {
            let unequal = matches!(op, CompareOp::Ne | CompareOp::LooseNe);
            self.record_site(s.inst, expr, SiteResolution::FoldBool(unequal));
            return Ok(self.types.boolean_literal(unequal));
        }
        // An unchecked index read may still produce `undefined`: keep those tests, but not of a
        // parameter, which holds its argument converted to the instance's parameter type.
        let undefined_test = matches!(
            (left, right),
            (Expr::TypeOf(value), Expr::String(tag)) | (Expr::String(tag), Expr::TypeOf(value))
                if tag == "undefined" && !self.unassigned_parameter(value)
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
                self.read_dynamic(s.inst, left, l);
                self.read_dynamic(s.inst, right, r);
            }
        }
        Ok(Ty::BOOLEAN)
    }

    /// Whether `expr` reads a parameter that is never assigned: the argument, which the call
    /// converted to the instance's parameter type.
    fn unassigned_parameter(&self, expr: &Expr) -> bool {
        let Expr::LocalGet(id) = expr else {
            return false;
        };
        (self
            .index
            .local_idx(*id)
            .and_then(|lidx| self.index.locals.rows.get(lidx)))
        .is_some_and(|local| {
            local.flags.contains(LocalFlags::PARAM) && !local.flags.intersects(LocalFlags::WRITTEN)
        })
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
