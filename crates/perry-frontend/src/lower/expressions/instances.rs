//! Lower a solved operation at its lexical expression.
use super::*;
use crate::engine::solve::{CallWrites, SiteEntry, SiteResolution};

impl<'s> FunctionBuilder<'s, '_> {
    pub(in crate::lower) fn site(&self, expr: &Expr) -> Result<SiteEntry> {
        self.shapes.specialization.site(self.frame.owner, expr)
    }

    pub(in crate::lower) fn erased_operand(&self, expr: &Expr) -> Result<bool> {
        Ok(self.site(expr)?.erased)
    }

    pub(in crate::lower) fn instance_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        required: bool,
    ) -> Result<Option<Value>> {
        self.evaluate_operand(ctx, expr, expected, required)
            .map(|operand| operand.value)
    }

    pub(super) fn evaluate_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        required: bool,
    ) -> Result<Operand> {
        self.evaluate_value(ctx, expr, expected, required)
            .map_err(|error| self.shapes.hir.locations.annotate_expression(error, expr))
    }

    fn evaluate_value(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        required: bool,
    ) -> Result<Operand> {
        let site = self.site(expr)?;
        if let Some(call) = self.named_call(expr, site) {
            return self.emit_named_call(ctx, call).map(|(ty, value)| Operand {
                ty: Some(ty),
                value,
            });
        }
        let result = if let Some(conversion) = site.conversion() {
            if !conversion.reads_operand() {
                self.discard_function_operand(ctx, expr)?;
            }
            conversion
                .emit(self, ctx, |b, ctx, input| {
                    b.instance_value(ctx, expr, input, site.resolution, true)?
                        .value
                        .ok_or_else(|| internal!("missing function operand"))
                })
                .map(Operand::emitted)
        } else {
            self.instance_value(ctx, expr, expected, site.resolution, required)
        };

        if self.variant_guards.depth() != 0 {
            self.invalidate_call(
                site.call_writes(Some(expr), &self.shapes.specialization.index.expressions),
            )?;
        }
        result
    }
    pub(super) fn invalidate_call(&mut self, writes: CallWrites) -> Result<()> {
        if self.variant_guards.depth() != 0 {
            let spec = &self.shapes.specialization;
            match writes {
                CallWrites::None => {}
                CallWrites::Invalidates(write) => {
                    write.invalidate(&mut self.variant_guards, &spec.index.locals)
                }
                CallWrites::Body(id) => {
                    if let Some(f) = self.signatures.solved.instance(id)?.source() {
                        let view = spec.template(f.instance);
                        spec.invalidate_writes(
                            f.instance,
                            view.body,
                            view.params.iter().filter_map(|p| p.default.as_ref()),
                            &mut self.variant_guards,
                        );
                    } else {
                        self.variant_guards.reenter(&spec.index.locals);
                    }
                }
            }
        }
        Ok(())
    }
    pub(in crate::lower) fn instance_value(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        site: Option<SiteResolution>,
        required: bool,
    ) -> Result<Operand> {
        let spec = &mut self.shapes.specialization;
        if !matches!(site, Some(SiteResolution::Boxed { .. }))
            && let Some(id) = spec.reference_at(self.frame.owner, expr, site)?
        {
            let value = self
                .shapes
                .specialization
                .closure_value(self.frame.owner, id)
                .ok_or_else(|| unsupported_expression(expr))?;
            return self
                .closure_value(ctx, value, expected)
                .map(Operand::emitted);
        }
        use SiteResolution::*;
        let (get, set) = match site {
            Some(Assignment(fact)) if let Expr::LocalSet(id, rhs) = expr => {
                let value = self
                    .local_set(ctx, *id, rhs)
                    .map_err(|e| self.shapes.annotate_local(e, *id))?;
                self.variant_guards.assigned(*id, Some(fact), || {
                    self.shapes
                        .specialization
                        .index
                        .expressions
                        .literal_tag(rhs)
                });
                return Ok(Operand::emitted(value));
            }
            Some(ReadMember(id)) => (Some(id), None),
            Some(WriteMember(id)) => (None, Some(id)),
            Some(UpdateMember { get, set }) => (get, set),
            None | Some(Cell(_) | DynamicMember(_)) => (None, None),
            Some(site) => {
                return self
                    .solved_value(ctx, expr, expected, site, required)
                    .map_err(|error| match expr.byte_offset() {
                        Some(offset) => self.shapes.annotate_call(error, offset),
                        None => error,
                    });
            }
        };
        if let Expr::Closure { func_id, .. } = expr
            && let Some(identity) = spec.closure_value(self.frame.owner, *func_id)
        {
            return self
                .closure_value(ctx, identity, expected)
                .map(Operand::emitted);
        }
        match spec.index.expressions.wit_member(expr) {
            Some(crate::wit::BoundMember::Absent) => {
                return self.source_operand(ctx, &Expr::Undefined, expected, required);
            }
            Some(crate::wit::BoundMember::Static(id)) => {
                let (args, _) = hir_compat::call_arguments(expr)
                    .ok_or_else(|| internal!("expected a resource invocation"))?;
                return self
                    .resource_call(ctx, id, None, args)
                    .map(Operand::emitted);
            }
            _ => {}
        }
        if let Some(regex) = spec
            .solved
            .state
            .strings
            .regex(ctx, &spec.index.locals, expr)
        {
            return self
                .regex_operand(ctx, regex)
                .map(Operand::emitted)
                .map_err(|error| match expr.byte_offset() {
                    Some(offset) => self.shapes.annotate_call(error, offset),
                    None => error,
                });
        }
        if hir_compat::global_receiver(expr) {
            let global =
                self.named_global_slot(ctx, "globalThis".into(), JsonType::get(ctx).into())?;
            return self.load(ctx, global).map(Operand::emitted);
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            if let Some(id) = spec.template(self.frame.owner).argument_count(expr) {
                return self.load_local(ctx, id).map(Operand::emitted);
            }
            if let (Expr::ClassRef(class), Some(property)) = (object, key.name())
                && spec.index.expressions.static_field(object).is_some()
            {
                return self
                    .load_local(ctx, self.shapes.static_field(object, class, property)?)
                    .map(Operand::emitted);
            }
            let (receiver_ty, receiver) = self
                .value_with_type(ctx, object, None, false)
                .map_err(|e| self.shapes.annotate_member(e, key.offset()))?;
            let (ty, access) = match (key, receiver_ty) {
                (hir_compat::MemberKey::Named(name, offset), Some(ty)) => {
                    let (ty, access) = self.evaluate_fact(ctx, |solver, state| {
                        solver.property_read(state, object, name, offset, ty)
                    })?;
                    Self::check_member_read(site, access);
                    (Some(ty), access)
                }
                _ => (None, site),
            };
            let value = self.read_member(ctx, object, receiver, key, access, true)?;
            return Ok(Operand { ty, value });
        }
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            if matches!(site, Some(DynamicMember(_))) {
                let receiver = self.defined_operand(ctx, object)?;
                let key = self.member_key(ctx, key)?;
                let value = self.dynamic_operand(ctx, value)?;
                return self
                    .dynamic_property(ctx, receiver, key, Some(value))
                    .map(Operand::emitted);
            }
            return match key {
                hir_compat::MemberKey::Named(name, _) => self
                    .set_field(ctx, object, name, value, set)
                    .map(Operand::emitted),
                hir_compat::MemberKey::Computed(index, _) => self
                    .set_index(ctx, object, index, value)
                    .map(Operand::emitted),
            };
        }
        let value = match expr {
            Expr::PropertyUpdate {
                object,
                property,
                op,
                prefix,
                ..
            } => self.property_update(ctx, object, property, op, *prefix, (get, set))?,
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object)
                if let Some(id) = get =>
            {
                let object = self.expression(ctx, object)?;
                Member::Accessor(self.defined(ctx, object)?, id).read(self, ctx)?
            }
            _ => return self.source_operand(ctx, expr, expected, required),
        };
        Ok(Operand::emitted(value))
    }

    fn solved_value(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        site: SiteResolution,
        required: bool,
    ) -> Result<Operand> {
        use SiteResolution::*;
        let result = match (site, expr) {
            (ClassValue(id, member), _) if let Some((_, op)) = hir_compat::class_op(expr) => {
                use hir_compat::ClassOp::*;
                let source = &self.shapes.specialization.bodies.classes[id];
                let class = if let Fresh {
                    parent,
                    captures,
                    simple,
                } = op
                {
                    ensure_unsupported!(
                        simple,
                        "evaluated class definition requires a class environment"
                    );
                    let parent = parent.map(|p| self.dynamic_operand(ctx, p)).transpose()?;
                    let env = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
                    self.write_class_captures(ctx, env, captures)?;
                    self.new_class(ctx, source, env, parent)?
                } else {
                    self.class_object(ctx, source)?
                };
                if let Parent(parent_expr) = op {
                    let parent = self.dynamic_operand(ctx, parent_expr)?;
                    self.inherit_class(ctx, class, parent);
                    return Ok(Operand::emitted(None));
                }
                let home = if matches!(op, Home(false) | Member(_, _, false, _)) {
                    self.json_get(ctx, class, "prototype")
                } else {
                    class
                };
                if let (Some(arm), Member(key, _, _, kind)) = (member, op) {
                    let key = self.dynamic_operand(ctx, key)?;
                    let env = self.shared_class_environment(ctx, source.declaration.id)?;
                    self.class_member(ctx, home, key, env, (kind, arm))?;
                    return Ok(Operand::emitted(None));
                }
                home
            }
            (Boxed { arm, identity }, _) => {
                let module_function = matches!(expr, Expr::FuncRef(_))
                    || matches!(
                        self.shapes.specialization.index.views[identity.template].kind,
                        crate::engine::boundary::TemplateKind::Builtin(..)
                    );
                self.boxed_function(ctx, arm, identity, module_function)?
            }
            (ObjectSpread(ty), Expr::ObjectSpread { parts }) => {
                let value = self.object_spread(ctx, parts, expected, Some(ty))?;
                return Ok(Operand {
                    ty: Some(ty),
                    value: Some(value),
                });
            }
            (BranchResult(ty) | TypedArray(ty), _) => {
                let carrier = match expected {
                    Some(ty)
                        if matches!(
                            Kind::of(ctx, present_type(ctx, ty)),
                            Some(Kind::Record | Kind::Variant | Kind::ValueUnion | Kind::Array)
                        ) =>
                    {
                        ty
                    }
                    _ => self.shapes.resolved_binding(ty)?.carrier,
                };
                let mut operand = self.source_operand(ctx, expr, Some(carrier), required)?;
                operand.ty = Some(ty);
                return Ok(operand);
            }
            (Call(_), Expr::NewDynamic { callee, args, .. }) => {
                let callee = self.dynamic_operand(ctx, callee)?;
                self.invoke_constructor(ctx, callee, None, Arguments::Plain(args))?
            }
            (Call(target), call) => {
                let call = crate::source::SourceCall::of(call)
                    .ok_or_else(|| internal!("solved call requires a call expression"))?;
                let ty = target.result(&self.shapes.specialization.solved.state);
                let value = self.invoke_site(ctx, target, call)?;
                return Ok(Operand {
                    ty: Some(ty),
                    value,
                });
            }
            (
                PromiseNew {
                    value_loc,
                    executor: Some(executor),
                    ..
                },
                Expr::New { args, .. },
            ) => self.new_promise(ctx, value_loc, executor, args)?,
            (CollectionNew(ty), _) => {
                let carrier = self.shapes.resolved_binding(ty)?.carrier;
                let mut operand = self.source_operand(ctx, expr, Some(carrier), required)?;
                operand.ty = Some(ty);
                return Ok(operand);
            }
            (PromiseReaction { helper, .. }, Expr::Call { callee, args, .. })
                if let Some((receiver, _)) = hir_compat::member(callee) =>
            {
                let arguments = std::iter::once((receiver, false)).chain(Arguments::Plain(args));
                return self
                    .invoke_arguments(
                        ctx,
                        self.signatures.solved.helper(helper)?,
                        std::iter::empty(),
                        arguments,
                        None,
                    )
                    .map(Operand::emitted);
            }
            (TimerStart { helper }, Expr::Call { args, .. }) => {
                self.start_timer(ctx, self.signatures.solved.helper(helper)?, args)?
            }
            (TimerClear { arg_ty }, Expr::Call { args, .. }) => {
                self.clear_timer_args(
                    ctx,
                    arg_ty.is_some_and(|t| !matches!(t, Ty::VOID | Ty::NULL)),
                    args,
                )?;
                if !required {
                    return Ok(Operand::emitted(None));
                }
                self.absent_literal(ctx, false, expected)?
            }
            (
                Builtin(method),
                Expr::Call {
                    callee,
                    args,
                    byte_offset,
                    ..
                },
            ) if let Some((receiver, key)) = hir_compat::member(callee) => {
                return self
                    .builtin_call(ctx, receiver, method, key.name(), args, Some(*byte_offset))
                    .map(Operand::emitted);
            }
            (
                Builtin(selected),
                Expr::NativeMethodCall {
                    object: Some(receiver),
                    method,
                    args,
                    ..
                },
            ) => {
                return self
                    .builtin_call(ctx, receiver, selected, Some(method), args, None)
                    .map(Operand::emitted);
            }
            (UsingCheck, _) if !required => return Ok(Operand::emitted(None)),
            (ResourceCall(id), Expr::Call { callee, args, .. })
                if let Some((object, _)) = hir_compat::member(callee) =>
            {
                let receiver = self.defined_operand(ctx, object)?;
                return self
                    .resource_call(ctx, id, Some(receiver), args)
                    .map(Operand::emitted);
            }
            (ClassNew(id), Expr::New { args, .. } | Expr::NewDynamic { args, .. }) => {
                if let Expr::NewDynamic { callee, .. } = expr {
                    self.effect(ctx, callee)?;
                }
                let class = &self.shapes.specialization.bodies.classes[id];
                self.class_new(ctx, class, args)?
            }
            (
                ZeroSizedFieldSet,
                Expr::PropertySet { object, value, .. }
                | Expr::PutValueSet {
                    target: object,
                    value,
                    ..
                },
            ) => {
                self.discard_function_operand(ctx, object)?;
                self.discard_function_operand(ctx, value)?;
                return if required {
                    self.absent_literal(ctx, false, expected)
                        .map(Operand::emitted)
                } else {
                    Ok(Operand::emitted(None))
                };
            }
            (Selected(arm), _)
                if let Some((effect, operand)) = hir_compat::selected_operand(expr, arm) =>
            {
                if let Some(effect) = effect {
                    self.effect(ctx, effect)?;
                }
                return self.evaluate_operand(ctx, operand, expected, required);
            }
            (FoldBool(value), Expr::ArrayIsArray(operand)) => {
                self.discard_function_operand(ctx, operand)?;
                self.boolean(ctx, value)
            }
            (FoldBool(value), Expr::Compare { left, right, .. }) => {
                self.discard_function_operand(ctx, left)?;
                self.discard_function_operand(ctx, right)?;
                self.boolean(ctx, value)
            }
            (FuncTypeOf(ty), Expr::TypeOf(operand)) => match ty {
                Some(ty) => self.callable_typeof(ctx, operand, ty)?,
                None => {
                    self.discard_function_operand(ctx, operand)?;
                    self.string(ctx, "function")
                }
            },

            _ => bail_internal!("solved operation does not match its source expression"),
        };
        Ok(Operand::emitted(result))
    }
}
