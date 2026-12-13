//! Lower a solved operation at its lexical expression.
use super::*;
use crate::engine::solve::{HelperId, Runtime, SiteEntry, SiteResolution, ValueCoercion};
use crate::engine::types::Ty;
use crate::lower::classes::Heritage;
use crate::source::constructors;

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
        let previous = std::mem::replace(
            &mut self.runtime_site,
            self.shapes
                .specialization
                .instances
                .expressions()
                .index(expr),
        );
        let result = if let Some(conversion) = site.conversion {
            if !conversion.reads_operand() {
                self.discard_function_operand(ctx, expr)?;
            }
            conversion
                .emit(self, ctx, expected, |b, ctx, input| {
                    match b.instance_value(ctx, expr, input, site.resolution, true)? {
                        Some(value) => Ok(value),
                        None if matches!(conversion, ValueCoercion::Absent { .. }) => {
                            b.absent_literal(ctx, false, input)
                        }
                        None => Err(internal!("missing value operand for conversion")),
                    }
                })
                .map(Some)
        } else {
            self.instance_value(ctx, expr, expected, site.resolution, required)
        };
        let result = match result {
            Ok(Some(value)) => self.guarded_primitive(ctx, expr, value).map(Some),
            other => other,
        };
        if self.variant_guards.depth() != 0
            && let Some(site) = self.runtime_site
        {
            self.shapes
                .specialization
                .call_written(self.frame.owner, site, |local| {
                    self.variant_guards.assign(local)
                });
        }
        self.runtime_site = previous;
        result.map_err(|e| self.shapes.locations.annotate_expression(e, expr))
    }

    /// A dynamic value read where a `typeof` guard proves it primitive converts to that type,
    /// as the solver types the read.
    fn guarded_primitive(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        value: Value,
    ) -> Result<Value> {
        if !value.get_type(ctx).deref(ctx).is::<JsonType>() {
            return Ok(value);
        }
        let target: TypeHandle = match self.variant_guards.primitive(expr) {
            Some("string") => perry_mir::StringType::get(ctx).into(),
            Some("number") => FP64Type::get(ctx).into(),
            Some("boolean") => IntegerType::get(ctx, 1, Signedness::Signless).into(),
            Some("bigint") => return Ok(self.intrinsic(ctx, Intrinsic::JsonBigInt, vec![value])),
            _ => return Ok(value),
        };
        self.fit(ctx, value, target)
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
            && let Some(id) = plans.reference(self.frame.owner, expr)
        {
            let value = self
                .shapes
                .specialization
                .closure_value(self.frame.owner, id)
                .ok_or_else(|| unsupported_expression(expr))?;
            return self.closure_value(ctx, value, expected).map(Some);
        }
        use SiteResolution::*;
        let (get, set) = match site {
            Some(ReadMember(id)) => (Some(id), None),
            Some(WriteMember(id)) => (None, Some(id)),
            Some(UpdateMember { get, set }) => (get, set),
            None | Some(Cell(_) | DynamicMember(_) | DisplayException { .. }) => (None, None),
            Some(site) => {
                return self
                    .solved_value(ctx, expr, expected, site, required)
                    .map_err(|error| match expr.byte_offset() {
                        Some(offset) => self.shapes.annotate_call(error, offset),
                        None => error,
                    });
            }
        };
        if let Some(target) = self.runtime_target(Runtime::GlobalBinding)
            && let Some(lookup) = hir_compat::GlobalLookup::of(expr)
        {
            let (name, required) = match lookup {
                hir_compat::GlobalLookup::Required(name) => (name, true),
                hir_compat::GlobalLookup::Optional(name) => (name, false),
            };
            let name = self.string(ctx, name);
            let required = self.boolean(ctx, required);
            return self.call_instance(ctx, target.target, &[name, required]);
        }
        if hir_compat::global_receiver(expr) {
            let global =
                self.named_global_slot(ctx, "globalThis".into(), JsonType::get(ctx).into())?;
            return self.load(ctx, global).map(Some);
        }
        if let Expr::IndexGet { object, .. } = expr
            && let Some(pattern) = self.frame.pattern(object)
        {
            if !required {
                return Ok(None);
            }
            return self.dynamic_value(ctx, pattern.input).map(Some);
        }
        if let Some(class) = crate::engine::boundary::builtin_prototype(expr) {
            let name = self.string(ctx, class);
            return Ok(Some(self.intrinsic(
                ctx,
                Intrinsic::JsonBuiltinPrototype,
                vec![name],
            )));
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            if let (Expr::ClassRef(class), Some(property)) = (object, key.name())
                && plans.expressions().static_field(object).is_some()
            {
                if let Some(reflective) = self.reflective_class(object) {
                    let constructor = self.class_object(ctx, reflective)?;
                    let key = self.string(ctx, property);
                    return self.dynamic_property(ctx, constructor, key, None).map(Some);
                }
                return self
                    .load_local(ctx, self.shapes.static_field(object, class, property)?)
                    .map(Some);
            }
            let receiver = self
                .expression(ctx, object)
                .map_err(|e| self.shapes.annotate_member(e, key.offset()))?;
            // A member of a value that never exists is never read.
            if self.never_values.contains(&receiver) {
                return Ok(Some(receiver));
            }
            if matches!(site, Some(DynamicMember(_))) {
                let key = self.member_key(ctx, key)?;
                return self.dynamic_property(ctx, receiver, key, None).map(Some);
            }
            return self.read_member(ctx, object, receiver, key, get);
        }
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            if matches!(site, Some(DynamicMember(_))) {
                let (receiver, private) = self.assigned_receiver(ctx, object)?;
                let key = self.member_key(ctx, key)?;
                let value = self.dynamic_operand(ctx, value)?;
                self.private_write(ctx, receiver, private)?;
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
            Expr::IndexUpdate {
                object,
                index,
                op,
                prefix,
                ..
            } => {
                let dynamic = matches!(site, Some(DynamicMember(_)));
                self.index_update(ctx, (object, index, dynamic), op, *prefix)?
            }
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object)
                if let Some(id) = get =>
            {
                let object = self.expression(ctx, object)?;
                Member::Accessor(self.defined(ctx, object)?, id).read(self, ctx)?
            }
            // Each evaluation of a class definition creates its class object, as the solver types.
            Expr::ClassIsFirstEvaluation { value, .. } => {
                self.discard_function_operand(ctx, value)?;
                self.boolean(ctx, false)
            }
            _ => return self.source_operand(ctx, expr, expected, required),
        };
        Ok(Some(value))
    }

    /// The new array `array` as its storage `storage` holds it: a built-in creates the array
    /// with the elements it produces, and code that writes others into it reads a copy whose
    /// element type also takes those. A storage that may be absent holds the present array.
    fn stored_array(
        &mut self,
        ctx: &mut Context,
        array: Value,
        storage: TypeHandle,
    ) -> Result<Value> {
        let produced = array.get_type(ctx);
        let storage = present_type(ctx, storage);
        let Some(element) = perry_mir::typed::<ArrayType>(ctx, storage) else {
            return Ok(array);
        };
        if produced == storage || !produced.deref(ctx).is::<ArrayType>() {
            return Ok(array);
        }
        let element = element.deref(ctx).element();
        use crate::lower::control_flow::{ArrayOutput, Holes, Input};
        // A built-in's array has no holes.
        self.collect_items(
            ctx,
            Input::Array(array, Holes::Dense),
            |b, ctx, item, _, _| b.fit(ctx, item, element).map(ArrayOutput::Item),
        )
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
        let result = match (site, expr) {
            (ResolvedIntrinsic(op), Expr::Call { args, .. }) => {
                return self.bridged_intrinsic(ctx, op, args);
            }
            (Unsupported(message), _) => bail_unsupported!("{message}"),
            (
                RuntimeCall { target, hooks },
                Expr::JsonStringify(value) | Expr::JsonStringifyFull(value, ..),
            ) => {
                let value = self.stringify_operand(ctx, value)?;
                crate::lower::json::dynamic_form(ctx, value.get_type(ctx))?;
                let replacer = if let Expr::JsonStringifyFull(_, replacer, space) = expr {
                    ensure_unsupported!(
                        matches!(**space, Expr::Null | Expr::Undefined),
                        "{JSON_CALLBACKS}"
                    );
                    if matches!(**replacer, Expr::Null | Expr::Undefined) {
                        self.absent_literal(ctx, false, None)?
                    } else {
                        self.expression(ctx, replacer)?
                    }
                } else {
                    self.absent_literal(ctx, false, None)?
                };
                let hooks = self.boolean(ctx, hooks);
                return self.call_instance(ctx, target, &[value, replacer, hooks]);
            }
            (Literal(value), _) => return self.source_operand(ctx, value, expected, required),
            (Regex(literal), _) => {
                let args = constructors::regexp(expr);
                if literal.is_none()
                    && let Some(args) = args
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
                for arg in args.into_iter().flat_map(|args| args.operands()) {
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
            (ClassValue(id, member), _) if let Some((_, op)) = hir_compat::class_op(expr) => {
                use hir_compat::ClassOp::*;
                let source = &self.shapes.specialization.bodies.classes[id];
                let own = crate::source::ClassId(source.declaration.id);
                if let (Some(arm), Member(key, _, is_static, kind)) = (member, op) {
                    let key = self.dynamic_operand(ctx, key)?;
                    let key = self.property_key(ctx, key)?;
                    let member = crate::lower::classes::ComputedMember {
                        key,
                        is_static,
                        kind,
                        arm,
                    };
                    if source.per_evaluation {
                        self.frame
                            .class_members
                            .entry(own)
                            .or_default()
                            .push(member);
                    } else {
                        let class = self.class_object(ctx, source)?;
                        let env = self.shared_class_environment(ctx, own.0)?;
                        self.computed_member(ctx, class, env, member)?;
                    }
                    return Ok(None);
                }
                let class = if let Fresh {
                    parent,
                    captures,
                    statics,
                } = op
                {
                    // HIR evaluates a parent expression; a parent class declaration is static.
                    let parent = match (parent, source.parent) {
                        (Some(parent), _) => Some(self.heritage(ctx, parent)?),
                        (None, Some(id)) => {
                            let parent = &self.shapes.specialization.bodies.classes[id];
                            Some(Heritage::Class(self.class_object(ctx, parent)?))
                        }
                        (None, None) => None,
                    };
                    let env = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
                    let class = self.new_class(ctx, source, env, parent)?;
                    // Methods and static blocks can capture the class's own lexical binding.
                    if let Some(owner) = statics.owner {
                        let binding = self.local_binding(owner)?;
                        self.assign_local(ctx, binding, class)?;
                    }
                    self.write_class_captures(ctx, env, captures)?;
                    // The definition reads the variables of the defining function from this
                    // evaluation's class environment.
                    let outer = self.frame.class_environment.replace((own, env));
                    // The steps compute the keys of computed fields, which this evaluation's
                    // class environment keeps.
                    for step in statics.definition_steps {
                        match step {
                            Expr::StaticFieldSet { field_name, .. } => {
                                self.class_slot(ctx, env, field_name, step)?;
                            }
                            step => self.effect(ctx, step)?,
                        }
                    }
                    if let Some(members) = self.frame.class_members.remove(&own) {
                        for member in members {
                            self.computed_member(ctx, class, env, member)?;
                        }
                    }
                    self.initialize_statics(ctx, source, class, env, statics)?;
                    self.frame.class_environment = outer;
                    class
                } else {
                    self.class_object(ctx, source)?
                };
                if let Parent(parent) = op {
                    let heritage = self.heritage(ctx, parent)?;
                    self.inherit(ctx, class, heritage)?;
                    return Ok(None);
                }
                if let Home(false) = op {
                    self.json_get(ctx, class, "prototype")
                } else {
                    class
                }
            }
            (Environment(value), _) => self.closure_value(ctx, value, expected)?,
            (Boxed { arm, identity, env }, _) => {
                let module_function = matches!(expr, Expr::FuncRef(_));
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
                let value = self.source_operand(ctx, expr, Some(ty), required)?;
                return match value {
                    Some(array) if matches!(site, TypedArray(_)) => {
                        self.stored_array(ctx, array, ty).map(Some)
                    }
                    other => Ok(other),
                };
            }
            (Call(_), Expr::NewDynamic { callee, args, .. }) => {
                let callee = self.dynamic_operand(ctx, callee)?;
                self.invoke_constructor(ctx, callee, None, Arguments::Plain(args))?
            }
            (DivergingArgument(index), expr) => {
                let call = crate::source::SourceCall::of(expr)
                    .ok_or_else(|| internal!("missing source call for diverging argument"))?;
                if let crate::source::Callee::Value(callee) = call.callee {
                    self.discard_function_operand(ctx, callee)?;
                }
                for (i, (arg, spread)) in call.args.enumerate() {
                    if i == index {
                        return self.instance_operand(ctx, arg, expected, required);
                    }
                    if spread {
                        self.call_spread_input(ctx, arg, None)?;
                    } else {
                        self.discard_function_operand(ctx, arg)?;
                    }
                }
                bail_internal!("missing diverging argument")
            }
            (
                Call(target),
                Expr::ReflectApply {
                    func,
                    this_arg,
                    args,
                },
            ) if let Expr::Array(items, _) = args.as_ref() => {
                return self.invoke_forwarded(
                    ctx,
                    target,
                    func,
                    Some(this_arg),
                    Arguments::Plain(items),
                );
            }
            (
                Call(target),
                Expr::NativeMethodCall {
                    object: Some(object),
                    args,
                    ..
                },
            ) => {
                let receiver = self.defined_operand(ctx, object)?;
                return target.invoke(
                    self,
                    ctx,
                    None,
                    Some(receiver),
                    crate::lower::calls::CallArguments::Expressions(Arguments::Plain(args)),
                );
            }
            (Call(target), call) => {
                let call = crate::source::SourceCall::of(call)
                    .ok_or_else(|| internal!("solved call requires a call expression"))?;
                return self.invoke_site(ctx, target, call);
            }
            (Forward { target, apply }, call) => {
                let forwarded = crate::source::SourceCall::of(call).and_then(|call| {
                    let crate::source::Callee::Value(callee) = call.callee else {
                        return None;
                    };
                    Some((hir_compat::member(callee)?.0, call.args.forwarded(apply)?))
                });
                let (function, (receiver, args)) =
                    forwarded.ok_or_else(|| internal!("a forwarded call reads call or apply"))?;
                return self.invoke_forwarded(ctx, target, function, receiver, args);
            }
            (
                Promise {
                    value_loc,
                    plan: crate::engine::solve::PromisePlan::Invoke(executor),
                    ..
                },
                Expr::New { args, .. },
            ) => self.new_promise(ctx, value_loc, executor, args)?,
            (
                Promise {
                    value_loc,
                    plan: crate::engine::solve::PromisePlan::Invoke(executor),
                    ..
                },
                Expr::Await(operand, byte_offset),
            ) => self.await_thenable(ctx, value_loc, executor, operand, *byte_offset)?,
            (
                Promise {
                    plan: crate::engine::solve::PromisePlan::DynamicAwait,
                    ..
                },
                Expr::Await(operand, _),
            ) => {
                let value = self.expression(ctx, operand)?;
                let promise = self
                    .runtime_call(ctx, Runtime::AssimilateThenable, &[value])?
                    .ok_or_else(|| internal!("missing thenable assimilation function"))?;
                self.emit_value(AwaitOp::new(ctx, promise).to_diag(ctx)?, ctx)
            }
            (ReadFile { text }, Expr::Call { args, .. }) => self.read_file(ctx, args, text)?,
            (CollectionNew(ty), _) => {
                // A `Map` or `Set` constructed without type arguments or entries takes the layout
                // wanted where it is written, as TypeScript infers its type arguments from there.
                let wanted = crate::source::constructors::collection(expr)
                    .filter(|new| new.types.is_empty() && new.init.is_none())
                    .and_then(|new| {
                        expected
                            .filter(|&ty| self.shapes.boxed_collection(ctx, ty, new.kind).is_some())
                    });
                let ty = match wanted {
                    Some(ty) => ty,
                    None => self.shapes.resolved_binding(ty)?.carrier,
                };
                return self.source_operand(ctx, expr, Some(ty), required);
            }
            (PromiseReaction { helper, .. }, Expr::Call { callee, args, .. })
                if let Some((receiver, _)) = hir_compat::member(callee) =>
            {
                let arguments = std::iter::once((receiver, false)).chain(Arguments::Plain(args));
                return self.invoke_arguments(
                    ctx,
                    self.signatures.solved.helper(HelperId::Reaction(helper))?,
                    std::iter::empty(),
                    arguments,
                    None,
                );
            }
            (TimerStart { helper }, Expr::Call { args, .. }) => self.start_timer(
                ctx,
                self.signatures.solved.helper(HelperId::Timer(helper))?,
                args,
            )?,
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
            (Static(method), Expr::Call { args, .. }) => {
                self.static_call(ctx, method, args, expected)?
            }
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
            (ClassNew(id), Expr::New { .. } | Expr::NewDynamic { .. }) => {
                if let Expr::NewDynamic { callee, .. } = expr {
                    self.effect(ctx, callee)?;
                }
                let class = &self.shapes.specialization.bodies.classes[id];
                self.class_new(ctx, class, expr)?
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
            (
                FoldBool(value),
                Expr::ArrayIsArray(operand)
                | Expr::InstanceOf { expr: operand, .. }
                | Expr::PrivateBrandCheck {
                    object: operand, ..
                },
            ) => {
                self.discard_function_operand(ctx, operand)?;
                self.boolean(ctx, value)
            }
            (
                PrivateSlot,
                Expr::PrivateBrandCheck {
                    object,
                    class_id,
                    field_name,
                    ..
                },
            ) => {
                let record = self.expression(ctx, object)?;
                let key = perry_hir::private_names::private_value_key(*class_id, field_name);
                let present = FieldPresentOp::new(ctx, record, key).to_diag(ctx)?;
                self.emit_value(present, ctx)
            }
            (IsClass(id), Expr::PrivateBrandCheck { object, .. }) => {
                let value = self.dynamic_operand(ctx, object)?;
                let source = (self.shapes.specialization.bodies.classes.get(id))
                    .ok_or_else(|| internal!("missing class of a static private name"))?;
                let class = self.class_object(ctx, source)?;
                self.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![value, class])
            }
            (FoldBool(value), Expr::NativeMethodCall { args, .. } | Expr::Call { args, .. }) => {
                for arg in args {
                    self.discard_function_operand(ctx, arg)?;
                }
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
            (
                FunctionEquality { ty, shared },
                Expr::Compare {
                    op, left, right, ..
                },
            ) => self.function_comparison(ctx, op, [left, right], [ty, shared])?,
            (
                Primitive(conversions),
                Expr::Binary {
                    op, left, right, ..
                },
            ) => self.binary_expression(ctx, op, [left, right], conversions)?,
            (
                Primitive(conversions),
                Expr::Compare {
                    op, left, right, ..
                },
            ) => self.comparison(ctx, op, [left, right], conversions)?,
            (Primitive(conversions), Expr::Unary { op, operand }) => {
                self.unary(ctx, op, operand, conversions)?
            }

            _ => bail_internal!("solved operation does not match its source expression"),
        };
        Ok(Some(result))
    }
}
