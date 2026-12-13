//! Expression, property, collection-constructor, and object-spread evaluation.
use super::*;
use crate::source::constructors;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn contextual_literal(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        target: Ty,
    ) -> Result<Ty> {
        let inferred = self.eval_expected(s, expr, Some(target))?;
        let eligible = match (expr, self.types.kind(inferred)) {
            (Expr::Array(..), TyKind::Tuple(_)) => !self.types.contains_func(inferred),
            (_, TyKind::Object { index: None, .. })
                if hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
                    .is_some() =>
            {
                let fresh = self.fresh_result_type(expr, inferred);
                self.types
                    .accepts_result(self.ctx, self.decls, target, fresh, |loc| {
                        Some(self.facts.resolve(loc).1)
                    })
            }
            _ => false,
        };
        if !eligible {
            return Ok(inferred);
        }
        self.record_coercion(s.inst, expr, inferred, target);
        Ok(self.declared_storage(Some(s.inst), target, inferred))
    }

    fn contextual_branch(&mut self, expr: &Expr, inferred: Ty, other: Ty) -> Ty {
        let (present, _) = self.types.strip_nullish(other);
        if self.is_shaped_as(inferred, present) {
            return present;
        }
        self.contextual_array(expr, inferred, present)
            .unwrap_or(inferred)
    }

    /// Whether a value of type `inferred` is one of type `target` as written: the same WIT
    /// type, or an object literal with the structure of the named `target`.
    pub(super) fn is_shaped_as(&mut self, inferred: Ty, target: Ty) -> bool {
        if inferred == target {
            return true;
        }
        let wit_id = |name| {
            let value = self.decls.foreign_type(self.ctx, name)?;
            Some(crate::wit::WitValue {
                ty: wit_parser::Type::Id(value.canonical_id()?),
                ..value
            })
        };
        if let (TyKind::Named(left), TyKind::Named(right)) =
            (self.types.kind(inferred), self.types.kind(target))
            && wit_id(left).is_some_and(|id| wit_id(right) == Some(id))
        {
            return true;
        }
        matches!(self.types.kind(inferred), TyKind::Object { .. })
            && self.types.kind(target).nominal().is_some()
            && crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                .structure(target)
                == Some(inferred)
    }

    /// A fresh literal can take its contextual array layout. Keep the allocation
    /// site for lowering and never transfer another value's origin to it.
    pub(super) fn contextual_array(&mut self, expr: &Expr, inferred: Ty, target: Ty) -> Option<Ty> {
        let Expr::Array(elements, _) = expr else {
            return None;
        };
        match self.types.kind(inferred) {
            kind @ TyKind::Array(_)
                if kind == self.types.kind(target)
                    && self.types.tracked_array(target).is_none() =>
            {
                Some(target)
            }
            TyKind::Cell {
                loc,
                kind: CellKind::Array,
            } if elements.is_empty() => {
                let element = self.types.listed(target)?;
                self.write_cell(loc, element);
                Some(self.types.array(element))
            }
            _ => None,
        }
    }

    /// The literal type of a literal expression. Only tests, switch cases and arguments of
    /// switch-tested parameters carry literal types; values elsewhere stay widened.
    pub(super) fn literal_type(&mut self, expr: &Expr) -> Option<Ty> {
        Some(match expr {
            Expr::String(text) => self.types.literal(self.ctx, text),
            Expr::Number(n) => self.types.number_literal(*n),
            Expr::Integer(n) => self.types.number_literal(*n as f64),
            Expr::Bool(b) => self.types.boolean_literal(*b),
            _ => return None,
        })
    }

    /// A function value: static until its template becomes dynamic, then a boxed `FUNCTION`
    /// created here, so each evaluation of a function expression has its own identity.
    fn boxed_value(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &Expr,
        identity: FuncIdentity,
    ) -> Result<Ty> {
        let ty = self.types.func(identity);
        if !self.is_dynamic(identity.template, s.inst) {
            return Ok(ty);
        }
        self.mark_escaping_env(ty);
        let arm = self.boxed_arm(identity, s.inst)?;
        self.record_site(
            s.inst,
            expr,
            SiteResolution::Boxed {
                arm,
                identity,
                env: None,
            },
        );
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn eval_expr(&mut self, s: &mut EvalState<'h>, expr: &'h Expr) -> Result<Ty> {
        self.eval_expected(s, expr, None)
    }

    pub(super) fn eval_expected(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        Ok(self.eval_operand(s, expr, expected)?.ty)
    }

    pub(super) fn eval_operand(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        expected: Option<Ty>,
    ) -> Result<Value> {
        let previous_site = std::mem::replace(
            &mut self.active_site,
            self.index
                .expressions
                .index(expr)
                .map(|site| (s.inst, site)),
        );
        if let Some((inst, site)) = self.active_site
            && let Some(entry) = self.inst_sites[inst].get_mut(site)
        {
            entry.narrowed = None;
            if matches!(expr, Expr::LocalGet(_))
                && matches!(entry.resolution, Some(SiteResolution::Literal(_)))
            {
                entry.resolution = None;
            }
        }
        let previous = s.current_span;
        s.current_span = self.hir.locations.expression_span(expr).or(previous);
        let result = self
            .eval_value(s, expr, expected)
            .map(|ty| self.complete_value(s.inst, expr, ty));
        s.current_span = previous;
        if let Some((_, site)) = std::mem::replace(&mut self.active_site, previous_site) {
            self.finish_writes(s, site, expr);
        }
        result
    }

    pub(super) fn eval_coerced(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        destination: Ty,
    ) -> Result<Ty> {
        let ty = self.eval_expr(s, expr)?;
        self.record_coercion(s.inst, expr, ty, destination);
        Ok(ty)
    }

    fn eval_value(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        if let Some(name) = hir_compat::global_name(expr)
            && !self.index.in_runtime(self.instances[s.inst].template)
        {
            // A global binding reaches its homes; the global object as a receiver reaches none,
            // and the runtime module's uses of a binding reach what its values do.
            self.facts.flags.homes.insert(Homes::binding(name));
        }
        if hir_compat::global_receiver(expr) {
            if hir_compat::global_name(expr) == Some("globalThis") {
                self.facts.flags.uses_global_this = true;
            }
            return Ok(Ty::DYNAMIC);
        }
        if let Some(template) = self.index.builtin(expr) {
            let identity = template.uncaptured();
            let ty = self.types.func(identity);
            self.make_dynamic(ty);
            return self.boxed_value(s, expr, identity);
        }
        if let Some(record) = self.index.locals.expression(expr) {
            return match record {
                hir_compat::RecordExpr::Value(inner) => self.eval_expr(s, inner),
                hir_compat::RecordExpr::Payload(_, inner) => {
                    let ty = self.eval_expr(s, inner)?;
                    let resolved = self.resolve_cell_read(s.inst, ty);
                    self.iterated_element_of(s.inst, resolved, inner)?;
                    Ok(ty)
                }
                hir_compat::RecordExpr::RequireObject(inner) => {
                    let ty = self.eval_expr(s, inner)?;
                    Ok(self.types.strip_nullish(ty).0)
                }
                hir_compat::RecordExpr::Length(src) => {
                    self.eval_expr(s, src)?;
                    Ok(Ty::NUMBER)
                }
                hir_compat::RecordExpr::Close { source, done, .. } => {
                    let src_ty = self.eval_expr(s, source)?;
                    let resolved = self.resolve_cell_read(s.inst, src_ty);
                    self.iterated_element_of(s.inst, resolved, source)?;
                    self.eval_expr(s, done)?;
                    Ok(Ty::VOID)
                }
                hir_compat::RecordExpr::RestAppend(array, item) => {
                    let array = self.eval_expr(s, array)?;
                    let ty = self.eval_expr(s, item)?;
                    self.push_values(s.inst, array, std::slice::from_ref(item), &[ty]);
                    Ok(array)
                }
            };
        }
        let declared = self.index.expressions.declared(expr);
        if let Some(SiteResolution::Literal(value)) = declared {
            return self.eval_value(s, value, expected);
        }
        if let Some(SiteResolution::Regex(literal)) = declared {
            if let Some(args) = constructors::regexp(expr) {
                let mut operands = args.operands();
                let pattern = operands
                    .next()
                    .map(|arg| self.eval_expr(s, arg))
                    .transpose()?;
                for arg in operands {
                    self.eval_expr(s, arg)?;
                }
                if args.flags.is_none()
                    && let Some(ty) = pattern
                    && matches!(self.types.kind(ty), TyKind::Regex(_))
                {
                    return Ok(ty);
                }
            }
            let shape = literal
                .map(|literal| literal.shape(self.ctx))
                .transpose()
                .map_err(|error| {
                    let template = self.index.view(self.instances[s.inst].template);
                    let locations = &self.hir.locations;
                    let error = error.with_fallback_span(locations.function_span(&template.name));
                    attach_inst_chain(&self.instances, self.index, locations, error, s.inst)
                })?
                .unwrap_or_default();
            return Ok(self.types.regex(shape));
        }
        if let Some(constructor) = constructors::collection(expr) {
            return self.eval_collection_constructor(s, expr, constructor);
        }
        if let Some(decision) = declared
            && let Some(args) = hir_compat::call_arguments(expr)
        {
            match decision {
                SiteResolution::Static(method) => return self.eval_static_call(s, method, args),
                SiteResolution::Import(id, kind) => {
                    let types = self.eval_args(s, args)?;
                    self.observe_promise_rejections(s.inst, &types);
                    return Ok(
                        if types.contains(&Ty::BOTTOM)
                            && matches!(expr, Expr::StaticMethodCall { .. })
                        {
                            Ty::BOTTOM
                        } else {
                            self.import_result(id, kind)
                        },
                    );
                }
                _ => {}
            }
        }
        if let Some(text) = self.eval_stringify(s, expr)? {
            return Ok(text);
        }

        if hir_compat::GlobalLookup::of(expr).is_some() {
            self.facts.flags.uses_global_this = true;
            self.demand_runtime(s.inst, Runtime::GlobalBinding)?;
            return Ok(Ty::DYNAMIC);
        }
        if let Some(call) = SourceCall::of(expr)
            && !(matches!(expr, Expr::New { .. })
                && self
                    .index
                    .expressions
                    .symbol(self.decls, expr)
                    .and_then(|symbol| symbol.class_id())
                    .is_some())
        {
            return self.eval_call(s, call);
        }
        if let Expr::PropertyGet {
            object,
            property,
            byte_offset,
            ..
        } = expr
            && matches!(object.as_ref(), Expr::GlobalGet(0))
        {
            return Err(self.unsupported_global(s, property, *byte_offset, "a value"));
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            self.clear_site(s.inst, expr);
            return match key {
                hir_compat::MemberKey::Named(name, offset) => {
                    self.eval_property_get(s, expr, object, name, offset)
                }
                hir_compat::MemberKey::Computed(index, offset) => {
                    let receiver = self.eval_object(s, object, key)?;
                    // Iteration that the frontend lowers to indexed reads of a temporary follows the
                    // iterator protocol of `runtime.ts` for a dynamic source.
                    if let Expr::LocalGet(id) = object
                        && self.index.locals.row(*id).is_some_and(|r| {
                            matches!(r.iteration, Some(hir_compat::Binding::Temporary))
                        })
                    {
                        let resolved = self.resolve_cell_read(s.inst, receiver);
                        self.iterated_element_of(s.inst, resolved, object)?;
                    }
                    self.eval_index(s, expr, receiver, index, offset)
                }
            };
        }
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            return self.eval_member_assignment(s, expr, object, key, value);
        }
        match expr {
            Expr::WellKnownSymbol("toStringTag") => {
                self.facts.flags.reads_to_string_tag = true;
                Ok(Ty::SYMBOL)
            }
            Expr::LocalGet(id) => {
                self.clear_site(s.inst, expr);
                self.eval_local_get(s, *id, Some(expr))
            }
            Expr::LocalSet(id, value) => {
                if self.index.locals.is_release(expr) {
                    return Ok(Ty::VOID);
                }
                let stored = self.eval_operand(s, value, None)?;
                let val_ty = stored.ty;
                if let Some(lidx) = self.index.local_idx(*id) {
                    self.bind_value(s.inst, lidx, stored);
                    if let Some(existing) = self.read_local_value(s.inst, lidx) {
                        let flags = self.index.locals.rows[lidx].flags;
                        if matches!(self.types.kind(existing), TyKind::Func(_))
                            || self.is_tagged_func_union_in(existing, s.inst)
                        {
                            let val_ty = self.escaping_type(s.inst, val_ty);
                            let joined = self.types.join(existing, val_ty);
                            let joined = self.escaping_type(s.inst, joined);
                            self.write_local_value(s, lidx, joined)?;
                        } else if let Some(promise) =
                            self.contextual_promise(s.inst, existing, val_ty)
                        {
                            self.write_local_value(s, lidx, promise)?;
                        } else if let TyKind::Cell { loc, kind } = self.types.kind(existing) {
                            if !kind.is_array()
                                || (!self.assign_array_storage(
                                    s.inst,
                                    loc,
                                    val_ty,
                                    !kind.is_conservative(),
                                ) && val_ty != Ty::BOTTOM)
                            {
                                self.write_loc(loc, Ty::OPEN);
                            }
                        } else if flags.is_explicit()
                            && (!flags.contains(LocalFlags::PARAM)
                                || flags.contains(LocalFlags::PARAM_ANNOTATED))
                            && [Ty::OPEN, Ty::DYNAMIC]
                                .contains(&self.index.locals.rows[lidx].declared)
                        {
                            // An `any` or `unknown` binding keeps its first value's type until a
                            // write of another type makes it hold dynamic values.
                            if val_ty != Ty::BOTTOM {
                                if let (Some(loc), Some(src)) = (
                                    self.types.tracked_array(existing),
                                    self.types.array_storage_loc(val_ty),
                                ) && self.facts.can_share_locations(self.types, loc, src)
                                {
                                    self.facts.merge_layouts(self.types, loc, src);
                                } else {
                                    let widened_val = self.types.widened(val_ty);
                                    let widened_existing = self.types.widened(existing);
                                    if self.types.representation(widened_val)
                                        != self.types.representation(widened_existing)
                                    {
                                        self.write_local_value(s, lidx, Ty::DYNAMIC)?;
                                    }
                                }
                            }
                        } else if (!flags.is_explicit()
                            && (flags.contains(LocalFlags::DEFERRED)
                                || self.types.strip_nullish(existing).1.is_some()
                                || !self.types.may_reference(existing)
                                    && (val_ty == Ty::DYNAMIC
                                        || !self.types.may_reference(val_ty))))
                            || (flags.contains(LocalFlags::PARAM)
                                && !flags.contains(LocalFlags::PARAM_ANNOTATED))
                            || self.types.is_open(existing)
                            || matches!(self.types.kind(existing), TyKind::Regex(_))
                        {
                            let val_ty = self.escaping_type(s.inst, val_ty);
                            let norm = self
                                .types
                                .normalize_for_storage(self.ctx, self.decls, val_ty);
                            self.write_local_value(s, lidx, norm)?;
                        } else if let Some(loc) = self.types.tracked_array(existing) {
                            self.assign_array_storage(s.inst, loc, val_ty, true);
                        }
                    }
                    if let Some(cur) = self.read_local_value(s.inst, lidx) {
                        self.record_coercion(s.inst, value, val_ty, cur);
                    }
                }
                Ok(val_ty)
            }
            Expr::PrivateBrandCheck {
                class_id,
                object,
                field_name,
                ..
            } => self.eval_brand_check(s, expr, object, (*class_id, field_name)),
            Expr::PrivateGuard {
                class_id,
                object,
                field_name,
                kind: 0,
                ..
            } => {
                let ty = self.eval_expr(s, object)?;
                // An instance of a subclass holds the private fields of its ancestors, which
                // their declaring class names apart; lowering checks that a dynamic value
                // holds the field. A class that a function defines has new private names on
                // each call, which no type tells apart.
                let declares = |id: ClassInstId| {
                    (self.index.ancestry(self.class_insts[id].class))
                        .any(|class| self.index.class(class).declaration.id == *class_id)
                };
                let per_evaluation = (self.index.classes.get(&ClassId(*class_id)))
                    .is_some_and(|class| class.per_evaluation);
                if (self.types.alternatives(&ty).iter()).all(|&alternative| {
                    match self.types.kind(alternative) {
                        TyKind::ClassInst(id) => declares(id),
                        kind => kind == TyKind::Dynamic && !per_evaluation,
                    }
                }) {
                    return Ok(ty);
                }
                let reason = match per_evaluation {
                    true => ", since a function defines the class",
                    false => "",
                };
                Err(Diagnostic::unsupported(format!(
                    "receiver of private field '{field_name}' must be an instance of its declaring class known at compile time{reason}"
                )))
            }
            expr if let Some((_, op)) = hir_compat::class_op(expr)
                && let Some(id) = self
                    .index
                    .expressions
                    .symbol(self.decls, expr)
                    .and_then(|s| s.class_id()) =>
            {
                self.eval_class_op(s, expr, id, op)
            }
            Expr::RegisterClassCaptures { captures, .. }
            | Expr::RefreshClassExprCaptures { captures, .. } => {
                if let Expr::RefreshClassExprCaptures { class_value, .. } = expr {
                    self.eval_expr(s, class_value)?;
                }
                for value in captures {
                    self.eval_coerced(s, value, Ty::DYNAMIC)?;
                }
                Ok(Ty::VOID)
            }
            Expr::ClassEnvGet { .. } => Ok(Ty::DYNAMIC),
            Expr::ClassCaptureValue { fallback, .. } => fallback
                .as_deref()
                .map_or(Ok(Ty::DYNAMIC), |e| self.eval_expr(s, e)),
            Expr::ClassEnvSet { value, .. } => self.eval_coerced(s, value, Ty::DYNAMIC),
            Expr::GetIterator(input) => {
                self.eval_coerced(s, input, Ty::DYNAMIC)?;
                Ok(Ty::DYNAMIC)
            }
            Expr::InstanceOf {
                expr: value,
                ty,
                ty_expr,
                ..
            } => {
                let (class, binding) = hir_compat::instance_class(ty, ty_expr.as_deref());
                self.eval_instance_of(s, expr, value, class, binding)
            }
            Expr::LinkGeneratorPrototype {
                obj,
                fixed_state: true,
                ..
            } => {
                if let Expr::Closure { captures, .. } = obj.as_ref() {
                    for &id in captures {
                        if let Some(local) = self.index.local_idx(id) {
                            let info = self.index.locals.rows[local];
                            if info.owner == self.instances[s.inst].template
                                && info.declared == Ty::OPEN
                                && info.flags.contains(LocalFlags::WRITTEN_FROM_CLOSURE)
                            {
                                self.write_local_value(s, local, Ty::DYNAMIC)?;
                            }
                        }
                    }
                }
                if self.index.view(self.instances[s.inst].template).generator
                    == Some(builtins::GeneratorKind::Async)
                {
                    self.read_home(s.inst, Home::AsyncGeneratorPrototype);
                    self.read_home(s.inst, Home::AsyncIteratorPrototype);
                    self.demand_runtime(s.inst, Runtime::AsyncGenerator)?;
                } else {
                    self.read_home(s.inst, Home::GeneratorPrototype);
                }
                self.eval_coerced(s, obj, Ty::DYNAMIC)?;
                Ok(Ty::DYNAMIC)
            }
            Expr::This => Ok(match s.receiver {
                Some(Receiver::Class(c)) => self.instance_type(s.inst, c),
                Some(Receiver::Object(ty)) => ty,
                None => Ty::OPEN,
            }),
            Expr::FuncRef(fid) => {
                let Some(template) = self.index.template_of_func(*fid) else {
                    return Ok(Ty::OPEN);
                };
                let identity = template.uncaptured();
                self.boxed_value(s, expr, identity)
            }
            Expr::Closure { func_id, .. } => {
                let Some(template) = self.index.template_of_func(*func_id) else {
                    return Ok(Ty::OPEN);
                };
                for local in self.index.closure_references(template) {
                    if let Some(ty) = self.read_local_value(s.inst, local) {
                        self.invalidate_conservative_cell(ty);
                    }
                }
                let identity = self.closure_identity(s.inst, template);
                let ty = self.types.func(identity);
                if self.index.view(template).captures_this && s.receiver.is_some() {
                    self.mark_escaping_env(ty);
                }
                self.record_site(s.inst, expr, SiteResolution::Closure(identity));
                if self.is_escaping_env(template, s.inst) {
                    for &local in self.index.template_captures(template) {
                        if let Some(cap_ty) = self.read_local_value(s.inst, local) {
                            self.mark_escaping_env(cap_ty);
                        }
                    }
                }
                self.boxed_value(s, expr, identity)
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                let operands = [self.eval_expr(s, left)?, self.eval_expr(s, right)?];
                // Each operand converts with ToPrimitive, which can call its methods.
                let hint = if *op == perry_hir::ir::BinaryOp::Add {
                    "default"
                } else {
                    "number"
                };
                let [l, r] = self.convert_operands(s.inst, expr, operands, hint)?;
                Ok(builtins::binary_result(self.types, *op, l, r))
            }
            Expr::Unary { op, operand } => {
                let ty = self.eval_expr(s, operand)?;
                if ty == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                if *op == perry_hir::ir::UnaryOp::Not {
                    if let Some(truth) = self.types.truth(self.ctx, ty, false) {
                        return Ok(self.types.boolean_literal(!truth));
                    }
                    return Ok(builtins::unary_result(*op, ty));
                }
                // A numeric operator converts its operand with ToPrimitive.
                let [ty] = self.convert_operands(s.inst, expr, [ty], "number")?;
                Ok(builtins::unary_result(*op, ty))
            }
            // The message converts with ToString, and the cause and options are stored where
            // dynamic code reads them.
            Expr::ErrorNew(Some(message))
            | Expr::TypeErrorNew(message)
            | Expr::RangeErrorNew(message)
            | Expr::ReferenceErrorNew(message)
            | Expr::SyntaxErrorNew(message) => {
                self.eval_children_boxing(s, expr, None, &[message])?;
                Ok(builtins::leaf_expr_type(self.ctx, self.types, expr))
            }
            Expr::ErrorNewWithCause {
                message,
                cause: options,
            }
            | Expr::ErrorNewWithOptions {
                message, options, ..
            } => {
                self.eval_children_boxing(s, expr, None, &[message, options])?;
                Ok(builtins::leaf_expr_type(self.ctx, self.types, expr))
            }
            // The keys of an object include its methods.
            Expr::ObjectKeys(object) | Expr::ForInKeys(object) => {
                let ty = self.eval_expr(s, object)?;
                if matches!(ty, Ty::BOTTOM | Ty::NEVER) {
                    return Ok(ty);
                }
                self.box_own_methods(ty);
                let ty = builtins::leaf_expr_type(self.ctx, self.types, expr);
                self.fresh_array(s.inst, expr, ty)
            }
            Expr::Logical {
                op, left, right, ..
            } => {
                let l = self.eval_expr(s, left)?;
                if let Some(test) = self.types.truth(self.ctx, l, *op == LogicalOp::Coalesce) {
                    let right_selected = if *op == LogicalOp::Or { !test } else { test };
                    self.record_site(
                        s.inst,
                        expr,
                        SiteResolution::Selected(usize::from(right_selected)),
                    );
                    return if right_selected {
                        self.eval_expr(s, right)
                    } else {
                        Ok(l)
                    };
                }
                let depth = s.guards.depth();
                if matches!(op, LogicalOp::And | LogicalOp::Or) {
                    s.guards.condition(left, *op == LogicalOp::And);
                }
                let start = s.guards.depth();
                let r = self.eval_expr(s, right)?;
                s.guards.finish_logical(left, depth, start);
                let r = match op {
                    LogicalOp::Coalesce | LogicalOp::Or => self.contextual_branch(right, r, l),
                    LogicalOp::And => r,
                };
                let res = builtins::logical_result(self.types, *op, l, r);
                let res = self.escaping_type(s.inst, res);
                self.record_site(s.inst, expr, SiteResolution::BranchResult(res));
                self.record_coercion(s.inst, left, l, res);
                self.record_coercion(s.inst, right, r, res);
                Ok(res)
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                let ty = self.eval_expr(s, condition)?;
                if let Some(truth) = self.types.truth(self.ctx, ty, false) {
                    self.record_site(s.inst, expr, SiteResolution::Selected(usize::from(truth)));
                    return self.eval_expr(s, if truth { then_expr } else { else_expr });
                }
                let branch = s.guards.branch();
                s.guards.condition(condition, true);
                let mut then_ty = self.eval_expr(s, then_expr)?;
                let then_arm = s.guards.other_arm(branch);
                s.guards.condition(condition, false);
                let mut else_ty = self.eval_expr(s, else_expr)?;
                s.guards.join(branch, then_arm, true, true);
                then_ty = self.contextual_branch(then_expr, then_ty, else_ty);
                else_ty = self.contextual_branch(else_expr, else_ty, then_ty);
                let joined = self.join_values(then_ty, else_ty);
                let joined = self.escaping_type(s.inst, joined);
                self.record_site(s.inst, expr, SiteResolution::BranchResult(joined));
                self.record_coercion(s.inst, then_expr, then_ty, joined);
                self.record_coercion(s.inst, else_expr, else_ty, joined);
                Ok(joined)
            }
            Expr::Void(operand) => {
                self.eval_expr(s, operand)?;
                Ok(Ty::VOID)
            }
            Expr::IsUndefinedOrBareNan(value) => {
                self.eval_expr(s, value)?;
                Ok(Ty::BOOLEAN)
            }
            Expr::Sequence(parts) if let Some(items) = hir_compat::const_tuple(parts) => {
                let slots = self.eval_args(s, items)?;
                if slots.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                for &slot in &slots {
                    self.mark_escaping_env(slot);
                }
                let tuple = self.types.tuple(&slots);
                self.record_site(s.inst, expr, SiteResolution::BranchResult(tuple));
                Ok(tuple)
            }
            Expr::Sequence(parts) => {
                let mut last = Ty::VOID;
                for part in parts {
                    last = self.eval_expr(s, part)?;
                }
                Ok(last)
            }
            Expr::ScopedTemp { id, value, body } => {
                let val_ty = self.eval_expr(s, value)?;
                if let Some(lidx) = self.index.local_idx(*id) {
                    self.write_local_value(s, lidx, val_ty)?;
                    self.bind_value(s.inst, lidx, self.operand(value));
                }
                self.eval_expr(s, body)
            }
            Expr::Await(promise, byte_offset) => self.eval_await(s, expr, promise, *byte_offset),
            Expr::QueueMicrotask(_) | Expr::ProcessNextTick { .. } => {
                let api = if matches!(expr, Expr::QueueMicrotask(_)) {
                    "queueMicrotask"
                } else {
                    "process.nextTick"
                };
                Err(self.annotate_expr_error(
                    s,
                    Diagnostic::unsupported(format!(
                        "{api} is not supported: this runtime has no microtask queue"
                    )),
                    0,
                ))
            }
            Expr::StructuredClone { value, .. } => self.eval_expr(s, value),
            Expr::Array(elements, _) => self.array_literal(s, expr, elements, expected),
            Expr::ArraySpread(items) => self.eval_array_spread(s, expr, items),
            Expr::Object(_) | Expr::ObjectSpread { .. } | Expr::New { .. }
                if let Some(pairs) = hir_compat::object_literal_pairs(
                    expr,
                    self.index.expressions.literal(expr),
                ) =>
            {
                let ty = self.eval_object_fields(s, pairs, expected)?;
                if matches!(expr, Expr::ObjectSpread { .. }) {
                    self.record_site(s.inst, expr, SiteResolution::ObjectSpread(ty));
                }
                Ok(ty)
            }
            Expr::ObjectSpread { parts } => {
                let ty = self.eval_object_spread(s, parts)?;
                self.record_site(s.inst, expr, SiteResolution::ObjectSpread(ty));
                Ok(ty)
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
                computed_keys,
            } => {
                let src = self.eval_expr(s, object)?;
                for key in computed_keys {
                    self.eval_expr(s, key)?;
                }
                if matches!(src, Ty::BOTTOM | Ty::NEVER) {
                    return Ok(src);
                }
                let (stripped, _) = self.types.strip_nullish(src);
                if stripped == Ty::DYNAMIC || !computed_keys.is_empty() {
                    return Ok(Ty::DYNAMIC);
                }
                if let Some(src_props) = self.object_props_of(stripped) {
                    let kept: Vec<_> = src_props
                        .into_iter()
                        .filter(|p| {
                            !exclude_keys
                                .iter()
                                .any(|k| k == self.types.name_str(p.name))
                        })
                        .collect();
                    return Ok(self.types.object(&kept, None));
                }
                Ok(Ty::OPEN)
            }
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object) => {
                self.eval_string_coerce(s, expr, object)
            }
            Expr::PropertyUpdate {
                object,
                property,
                byte_offset,
                ..
            } => self.eval_property_update(s, expr, object, property, *byte_offset),
            Expr::IndexUpdate {
                object,
                index,
                byte_offset,
                ..
            } => self.eval_index_update(s, expr, object, index, *byte_offset),
            Expr::JsonParse(text)
            | Expr::JsonParseTyped { text, .. }
            | Expr::JsonParseWithReviver(text, _) => {
                let input = self.eval_expr(s, text)?;
                self.convert_to_primitive(s.inst, input)?;
                if let Expr::JsonParseWithReviver(_, reviver) = expr {
                    self.eval_expr(s, reviver)?;
                }
                if matches!(expr, Expr::JsonParseTyped { .. }) {
                    let ty = self.index.expressions.annotation(expr)?;
                    Ok(if ty == Ty::OPEN { Ty::DYNAMIC } else { ty })
                } else {
                    Ok(Ty::DYNAMIC)
                }
            }
            Expr::StaticFieldGet { .. } => Ok(self.read_static_field(s.inst, expr)),
            Expr::StaticFieldSet { value, .. } => self.write_static_field(s, expr, value),
            Expr::New {
                class_name,
                type_args,
                byte_offset,
                ..
            } => self.eval_new(s, expr, class_name, type_args, *byte_offset),
            _ if let Some(args) = hir_compat::super_arguments(expr).or_else(|| {
                hir_compat::super_method(expr).map(|(_, args)| Arguments::Plain(args))
            }) =>
            {
                if let Some((method, _)) = hir_compat::super_method(expr) {
                    self.member_type(s.inst, expr, Ty::DYNAMIC, method, None)?;
                }
                if let Expr::ObjectSuperMethodCall { home, .. } = expr {
                    self.eval_coerced(s, home, Ty::DYNAMIC)?;
                }
                if hir_compat::super_arguments(expr).is_some()
                    && let Some(parent) = self.instances[s.inst]
                        .receiver
                        .and_then(Receiver::class)
                        .and_then(|class| self.class_insts[class].parent)
                {
                    let mut inputs = (Vec::new(), None);
                    for (argument, spread) in args {
                        let ty = self.push_input(s, &mut inputs, argument, spread, None)?;
                        self.record_coercion(s.inst, argument, ty, Ty::DYNAMIC);
                    }
                    self.bind_constructor(
                        parent,
                        &inputs.0,
                        classes::Construction::Super(s.inst, inputs.1),
                    );
                } else {
                    for (argument, _) in args {
                        self.eval_coerced(s, argument, Ty::DYNAMIC)?;
                    }
                }
                let target = self.boxed_dispatcher();
                self.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
                Ok(Ty::DYNAMIC)
            }
            Expr::ReflectApply {
                func,
                this_arg,
                args,
            } => self.eval_reflect_apply(s, expr, [func, this_arg, args]),
            Expr::NewDynamic {
                callee,
                args,
                byte_offset,
                ..
            } => {
                let constructor = self.eval_expr(s, callee)?;
                let arg_tys = self.eval_args(s, args)?;
                if let Expr::Call { callee, args, .. } = callee.as_ref()
                    && let Some(hir_compat::RuntimeCall::Unresolved(name)) =
                        hir_compat::runtime_call(callee, args)
                {
                    self.check_host_arguments(s, name, &arg_tys, *byte_offset)?;
                }
                if constructor == Ty::BOTTOM || arg_tys.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                if let TyKind::ClassConstructor(class) = self.types.kind(constructor) {
                    let id = self.construct_class(
                        class,
                        &arg_tys,
                        Vec::new(),
                        *byte_offset,
                        Some(s.inst),
                    )?;
                    self.bind_constructor(
                        id,
                        &arg_tys,
                        classes::Construction::Direct(s.inst, args),
                    );
                    self.record_site(s.inst, expr, SiteResolution::ClassNew(id));
                    return Ok(self.instance_type(s.inst, id));
                }
                self.record_coercion(s.inst, callee, constructor, Ty::DYNAMIC);
                self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                let target = self.boxed_dispatcher();
                self.record_site(
                    s.inst,
                    expr,
                    SiteResolution::Call(CallTarget::Method(target)),
                );
                Ok(Ty::DYNAMIC)
            }
            Expr::NativeMethodCall {
                object,
                method,
                args,
                ..
            } => {
                if let Some(value) = hir_compat::is_uint8_array(expr) {
                    return self.eval_brand_test(s, expr, value, "Uint8Array");
                }
                if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
                    self.eval_intrinsic(s, expr, op, inputs)?;
                    return Ok(builtins::leaf_expr_type(self.ctx, self.types, expr));
                }
                let arg_tys = self.eval_args(s, args)?;
                if hir_compat::is_response_json(expr) {
                    if let Some(&init_ty) = arg_tys.get(1) {
                        self.demand_response_init_hooks(s.inst, init_ty)?;
                    }
                    return Ok(self.types.named(self.ctx, "Response"));
                }
                if hir_compat::is_writable_to_web(expr) {
                    return Ok(self.types.named(self.ctx, "WritableStream"));
                }
                if let Some(obj) = object {
                    let obj_ty = self.eval_expr(s, obj)?;
                    if obj_ty == Ty::BOTTOM {
                        return Ok(Ty::BOTTOM);
                    }
                    let (stripped, _) = self.types.strip_nullish(obj_ty);
                    let function = self.member_function(stripped, BuiltinKey::Name(method))?;
                    let function = match function {
                        None if args.is_empty() => {
                            self.member_function(stripped, BuiltinKey::Getter(method))?
                        }
                        _ => function,
                    };
                    if let Some(template) = function {
                        return self.member_call(s.inst, expr, template, Some(stripped), arg_tys);
                    }
                    if hir_compat::is_array_insertion(method)
                        && self.push_values(s.inst, stripped, args, &arg_tys)
                    {
                        return Ok(Ty::NUMBER);
                    }
                }
                self.check_host_arguments(s, method, &arg_tys, 0)?;
                Ok(Ty::OPEN)
            }
            Expr::CryptoRandomFillSync {
                buffer,
                offset,
                size,
            } => {
                let ty = self.eval_expr(s, buffer)?;
                self.eval_expr(s, offset)?;
                self.eval_expr(s, size)?;
                Ok(ty)
            }
            Expr::TypeOf(operand) => self.eval_typeof(s, expr, operand),
            Expr::ArrayIsArray(value) => self.eval_brand_test(s, expr, value, "Array"),
            Expr::ObjectFreeze(value)
            | Expr::ObjectSeal(value)
            | Expr::ObjectPreventExtensions(value) => {
                if matches!(value.as_ref(), Expr::Array(items, _) if items.is_empty()) {
                    let array = self.types.array(Ty::DYNAMIC);
                    self.record_site(s.inst, value, SiteResolution::TypedArray(array));
                    return Ok(array);
                }
                self.eval_coerced(s, value, Ty::DYNAMIC)
            }
            Expr::SetFunctionPrototype { func, proto, .. } => {
                self.eval_coerced(s, func, Ty::DYNAMIC)?;
                self.eval_coerced(s, proto, Ty::DYNAMIC)
            }
            Expr::ObjectAssign { target, sources } => {
                self.note_dynamic_mutation(s.inst);
                // The target is dynamic where the sources' keys are written.
                self.note_element_write(Ty::DYNAMIC);
                let mut arguments = Vec::with_capacity(sources.len() + 1);
                let receiver = self.eval_coerced(s, target, Ty::DYNAMIC)?;
                arguments.push((target.as_ref(), receiver));
                for expr in sources {
                    let ty = self.eval_coerced(s, expr, Ty::DYNAMIC)?;
                    if !self.runs_natively(s.inst) {
                        self.note_assigned_keys(receiver, expr, ty);
                    }
                    arguments.push((expr, ty));
                }
                self.reflective_call(s.inst, Runtime::Assign, Some(&arguments))?;
                Ok(Ty::DYNAMIC)
            }
            Expr::Compare {
                op, left, right, ..
            } => self.eval_compare(s, expr, *op, left, right),
            Expr::ArrayPush {
                array_id, value, ..
            }
            | Expr::ArrayPushSpread {
                array_id,
                source: value,
            } => {
                let val_ty = self.eval_expr(s, value)?;
                if let Some(arr_ty) = self
                    .index
                    .local_idx(*array_id)
                    .and_then(|l| self.read_local_value(s.inst, l))
                {
                    let def = self.types.strip_nullish(arr_ty).0;
                    self.push_argument(
                        s.inst,
                        def,
                        value,
                        val_ty,
                        matches!(expr, Expr::ArrayPushSpread { .. }),
                    )?;
                }
                Ok(Ty::NUMBER)
            }
            Expr::Delete(target) => self.eval_delete(s, expr, target),
            Expr::In {
                property: key,
                object,
            }
            | Expr::ObjectHasOwn(object, key) => self.eval_presence(s, object, key),
            Expr::Update { id, .. } => {
                let prev = self.eval_local_get(s, *id, None)?;
                self.convert_to_primitive(s.inst, prev)?;
                let updated = self.updated(prev);
                if let Some(lidx) = self.index.local_idx(*id) {
                    self.bind_value(s.inst, lidx, Value::scalar(updated));
                    if !self.index.locals.rows[lidx].flags.is_explicit() {
                        self.write_local_value(s, lidx, updated)?;
                    }
                }
                Ok(updated)
            }
            _ => {
                if let Expr::NumberCoerce(operand) = expr {
                    let ty = self.eval_expr(s, operand)?;
                    self.convert_to_primitive(s.inst, ty)?;
                    return Ok(Ty::NUMBER);
                }
                if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
                    self.eval_intrinsic(s, expr, op, inputs)?;
                } else {
                    let child_obj = self.eval_children(s, expr, None)?;
                    if child_obj
                        && matches!(
                            expr,
                            Expr::MathMin(_)
                                | Expr::MathMax(_)
                                | Expr::MathMinSpread(_)
                                | Expr::MathMaxSpread(_)
                                | Expr::ParseInt { .. }
                                | Expr::Uint8ArraySet { .. }
                        )
                    {
                        self.reflective_call(s.inst, Runtime::ToPrimitive, None)?;
                    }
                }
                let ty = builtins::leaf_expr_type(self.ctx, self.types, expr);
                self.fresh_array(s.inst, expr, ty)
            }
        }
    }

    fn assign_array_storage(
        &mut self,
        inst: InstanceId,
        loc: LocId,
        val_ty: Ty,
        allow_share: bool,
    ) -> bool {
        let (def, _) = self.types.strip_nullish(val_ty);
        if let Some(src) = self.types.array_storage_loc(def) {
            if allow_share && self.facts.can_share_locations(self.types, loc, src) {
                self.facts.merge_layouts(self.types, loc, src);
            } else {
                let elem = self.read_loc(src, inst);
                self.write_cell(loc, elem);
            }
            true
        } else if let TyKind::Array(elem) = self.types.kind(def) {
            self.write_cell(loc, elem);
            true
        } else {
            false
        }
    }
}
