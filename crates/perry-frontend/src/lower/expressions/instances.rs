//! Lower a solved operation at its lexical expression.
use super::*;
use crate::engine::solve::{SiteEntry, SiteResolution};
use crate::engine::types::Ty;
use crate::source::ConstructorSites;

impl<'s> FunctionBuilder<'s, '_> {
    pub(in crate::lower) fn site(&self, expr: &Expr) -> Result<SiteEntry> {
        self.shapes
            .specialization
            .instances
            .site(self.frame.owner, expr)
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
        let site = self.site(expr)?;
        let result = if let Some(conversion) = site.conversion() {
            if !conversion.reads_operand() {
                self.discard_function_operand(ctx, expr)?;
            }
            conversion
                .emit(self, ctx, |b, ctx, input| {
                    b.instance_value(ctx, expr, input, site.resolution, true)?
                        .ok_or_else(|| internal!("missing function operand"))
                })
                .map(Some)
        } else {
            self.instance_value(ctx, expr, expected, site.resolution, required)
        };

        result.map_err(|e| self.shapes.locations.annotate_expression(e, expr))
    }
    pub(in crate::lower) fn instance_value(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        site: Option<SiteResolution>,
        required: bool,
    ) -> Result<Option<Value>> {
        let plans = &self.shapes.specialization.instances;
        if !matches!(site, Some(SiteResolution::Boxed { .. }))
            && let Some(id) = plans.reference_at(self.frame.owner, expr, site)?
        {
            let value = self
                .shapes
                .specialization
                .closure_value(self.frame.owner, id)
                .ok_or_else(|| unsupported!("this expression form is not supported yet"))?;
            return self.closure_value(ctx, value, expected).map(Some);
        }
        use SiteResolution::*;
        let (get, set) = match site {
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
        if hir_compat::global_receiver(expr) {
            let global =
                self.named_global_slot(ctx, "globalThis".into(), JsonType::get(ctx).into())?;
            return self.load(ctx, global).map(Some);
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            if let (Expr::ClassRef(class), Some(property)) = (object, key.name())
                && plans.expressions().static_field(object).is_some()
            {
                return self
                    .load_local(ctx, self.shapes.static_field(object, class, property)?)
                    .map(Some);
            }
            let receiver = self
                .expression(ctx, object)
                .map_err(|e| self.shapes.annotate_member(e, key.offset()))?;
            if matches!(site, Some(DynamicMember(_))) {
                let key = self.member_key(ctx, key)?;
                return self.dynamic_property(ctx, receiver, key, None).map(Some);
            }
            return self.read_member(ctx, object, receiver, key, get);
        }
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            if matches!(site, Some(DynamicMember(_))) {
                let receiver = self.defined_operand(ctx, object)?;
                let key = self.member_key(ctx, key)?;
                let value = self.dynamic_operand(ctx, value)?;
                return self
                    .dynamic_property(ctx, receiver, key, Some(value))
                    .map(Some);
            }
            return match key {
                hir_compat::MemberKey::Named(name, _) => {
                    self.set_field(ctx, object, name, value, set)
                }
                hir_compat::MemberKey::Computed(index, _) => {
                    self.set_index(ctx, object, index, value).map(Some)
                }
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
        Ok(Some(value))
    }

    fn solved_value(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        site: SiteResolution,
        required: bool,
    ) -> Result<Option<Value>> {
        use SiteResolution::*;
        let plans = &self.shapes.specialization.instances;
        let result = match (site, expr) {
            (Literal(value), _) => return self.source_operand(ctx, value, expected, required),
            (Regex(literal), _) => {
                if literal.is_none()
                    && let Some(args) = plans.regexp(expr)
                    && args.flags.is_none()
                    && let Some(pattern) = args.pattern
                {
                    let value = self.expression(ctx, pattern)?;
                    if kind(ctx, value)? == Kind::Regex {
                        for extra in args.extra {
                            self.effect(ctx, extra)?;
                        }
                        return Ok(Some(if args.construct {
                            self.intrinsic(ctx, Intrinsic::RegexClone, vec![value])
                        } else {
                            value
                        }));
                    }
                }
                let literal = literal.ok_or_else(|| {
                    unsupported!("RegExp construction is unsupported; use a bounded regex literal")
                })?;
                for arg in plans
                    .regexp(expr)
                    .into_iter()
                    .flat_map(|args| args.operands())
                {
                    self.effect(ctx, arg)?;
                }
                literal.parsed(ctx)?;
                let template =
                    self.emit_value(perry_mir::RegexConstOp::from_literal(ctx, literal), ctx);
                if literal.flags(ctx).contains(['g', 'y']) {
                    self.intrinsic(ctx, Intrinsic::RegexClone, vec![template])
                } else {
                    template
                }
            }
            (
                SuperConstructor {
                    target,
                    receiver,
                    declaring,
                    implementation,
                },
                _,
            ) if let Some(args) = hir_compat::super_arguments(expr) => {
                let class = &self.shapes.specialization.bodies.classes[receiver];
                let layer = |id| {
                    class
                        .layers
                        .iter()
                        .position(|l| crate::source::ClassId::of(l.declaration) == Some(id))
                        .ok_or_else(|| internal!("missing constructor in class lineage"))
                };
                let current = layer(declaring)?;
                let parent = implementation.map(layer).transpose()?;
                let mut this = self.class_this(ctx)?;
                if let Some(target) = target {
                    let signature = self.signatures.solved.instance(target)?;
                    let values =
                        self.bind_arguments(ctx, signature, 0, std::iter::once(this), args)?;
                    if parent == Some(0) {
                        self.initialize_class_fields(ctx, this, &class.layers[..1])?;
                    }
                    self.emit_signature_call(ctx, signature, values, None)?;
                } else if current == 0 && class.runtime_parent() {
                    let (_, env) = self
                        .frame
                        .class_environment
                        .ok_or_else(|| internal!("missing super environment"))?;
                    let base = self.json_get(ctx, env, "parent");
                    let packed = self.pack_arguments(ctx, args)?;
                    this = self.construct_parent(ctx, base, this, packed)?;
                    let slot = self
                        .frame
                        .this_slot
                        .ok_or_else(|| internal!("missing super receiver"))?;
                    self.store(ctx, slot, this);
                } else {
                    for (arg, _) in args {
                        self.effect(ctx, arg)?;
                    }
                }
                self.initialize_class_fields(
                    ctx,
                    this,
                    &class.layers[parent.map_or(0, |i| i + 1)..=current],
                )?;
                this
            }
            (SuperMethod(target), _) if let Some((_, args)) = hir_compat::super_method(expr) => {
                let receiver = self.class_this(ctx)?;
                return self.invoke_arguments(
                    ctx,
                    self.signatures.solved.instance(target)?,
                    std::iter::once(receiver),
                    Arguments::Plain(args),
                    None,
                );
            }
            (StaticHeritage, Expr::RegisterClassParentDynamic { parent_expr, .. }) if !required => {
                self.effect(ctx, parent_expr)?;
                return Ok(None);
            }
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
                    let arm = source
                        .boxed
                        .ok_or_else(|| internal!("missing class constructor arm"))?;
                    let env = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
                    self.write_class_captures(ctx, env, captures)?;
                    let prototype = self.layer_prototype(
                        ctx,
                        source
                            .layers
                            .last()
                            .ok_or_else(|| internal!("missing class layer"))?,
                        None,
                        Some(env),
                    )?;
                    let class = self.new_function(ctx, arm, env, 2, Some(prototype))?;
                    if let Some(parent) = parent {
                        self.inherit_class(ctx, class, parent);
                    }
                    class
                } else {
                    self.class_object(ctx, source)?
                };
                if let Parent(parent_expr) = op {
                    let parent = self.dynamic_operand(ctx, parent_expr)?;
                    self.inherit_class(ctx, class, parent);
                    return Ok(None);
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
                    return Ok(None);
                }
                home
            }
            (Environment(value), _) => self.closure_value(ctx, value, expected)?,
            (Boxed { arm, identity, env }, _) => {
                let module_function = matches!(expr, Expr::FuncRef(_))
                    || matches!(
                        self.shapes.specialization.templates[identity.template].kind,
                        crate::engine::boundary::TemplateKind::Builtin(..)
                    );
                self.boxed_function(ctx, arm, identity, env, module_function)?
            }
            (ObjectSpread(ty), Expr::ObjectSpread { parts }) => {
                self.object_spread(ctx, parts, expected, Some(ty))?
            }
            (BranchResult(ty) | TypedArray(ty), _) => {
                let ty = match expected {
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
                return self.source_operand(ctx, expr, Some(ty), required);
            }
            (Call(_), Expr::NewDynamic { callee, args, .. }) => {
                let callee = self.dynamic_operand(ctx, callee)?;
                self.invoke_constructor(ctx, callee, None, Arguments::Plain(args))?
            }
            (Call(target), call) => {
                let call = crate::source::SourceCall::of(call)
                    .ok_or_else(|| internal!("solved call requires a call expression"))?;
                return self.invoke_site(ctx, target, call);
            }
            (
                PromiseNew {
                    value_loc,
                    executor: Some(executor),
                    ..
                },
                Expr::New { args, .. },
            ) => self.new_promise(ctx, value_loc, executor, args)?,
            (ReadFile { text }, Expr::Call { args, .. }) => self.read_file(ctx, args, text)?,
            (CollectionNew(ty), _) => {
                let ty = self.shapes.resolved_binding(ty)?.carrier;
                return self.source_operand(ctx, expr, Some(ty), required);
            }
            (PromiseReaction { helper, .. }, Expr::Call { callee, args, .. })
                if let Some((receiver, _)) = hir_compat::member(callee) =>
            {
                let arguments = std::iter::once((receiver, false)).chain(Arguments::Plain(args));
                return self.invoke_arguments(
                    ctx,
                    self.signatures.solved.helper(helper)?,
                    std::iter::empty(),
                    arguments,
                    None,
                );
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
                    return Ok(None);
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
                return self.builtin_call(
                    ctx,
                    receiver,
                    method,
                    key.name(),
                    args,
                    Some(*byte_offset),
                );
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
                return self.builtin_call(ctx, receiver, selected, Some(method), args, None);
            }
            (Static(method), Expr::Call { args, .. }) => self.static_call(ctx, method, args)?,
            (UsingCheck, _) if !required => return Ok(None),
            (ResourceCall(id), _) => {
                let (args, _) = hir_compat::call_arguments(expr)
                    .ok_or_else(|| internal!("expected a member invocation"))?;
                let receiver = if let Expr::Call { callee, .. } = expr
                    && let Some((object, property)) = hir_compat::member(callee)
                    && (property.name().is_none() || hir_compat::class_receiver(object).is_none())
                {
                    let value = self.expression(ctx, object)?;
                    Some(self.defined(ctx, value)?)
                } else {
                    None
                };
                return self.resource_call(ctx, id, receiver, args);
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
                    self.absent_literal(ctx, false, expected).map(Some)
                } else {
                    Ok(None)
                };
            }
            (Selected(arm), _)
                if let Some((effect, operand)) = hir_compat::selected_operand(expr, arm) =>
            {
                if let Some(effect) = effect {
                    self.effect(ctx, effect)?;
                }
                return self.instance_operand(ctx, operand, expected, required);
            }
            (Local(id), _) => self.load_local(ctx, id)?,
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
        Ok(Some(result))
    }
}
