//! Lower a solved operation at its lexical expression.
use super::*;
use crate::engine::solve::{
    CallTarget, FunctionTarget, HelperId, MemberCall, Runtime, SiteEntry, SiteResolution, SuperPlan,
};
use crate::engine::types::Ty;
use crate::lower::classes::Heritage;
use crate::source::constructors;

impl<'s> FunctionBuilder<'s, '_> {
    fn regex_text(&mut self, ctx: &mut Context, value: Option<Value>) -> Result<Value> {
        let Some(value) = value else {
            return Ok(self.string(ctx, ""));
        };
        if Kind::of(ctx, value.get_type(ctx)) == Some(Kind::String) {
            return Ok(value);
        }
        let undefined = self.absence_match(ctx, value, Absence::Undefined)?;
        self.choose_string(
            ctx,
            undefined,
            |b, ctx| Ok(b.string(ctx, "")),
            |b, ctx| b.display(ctx, value),
        )
    }

    pub(in crate::lower) fn site(&self, expr: &Expr) -> Result<SiteEntry> {
        self.shapes
            .specialization
            .instances
            .site(self.frame.owner, expr)
    }

    pub(in crate::lower) fn erased_operand(&self, expr: &Expr) -> Result<bool> {
        Ok(self.site(expr)?.function.is_some())
    }

    pub(in crate::lower) fn with_runtime_site<T>(
        &mut self,
        expr: &Expr,
        apply: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let site = self
            .shapes
            .specialization
            .instances
            .expressions()
            .index(expr);
        let previous = std::mem::replace(&mut self.runtime_site, site);
        let value = apply(self);
        self.runtime_site = previous;
        value
    }

    pub(in crate::lower) fn instance_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        required: bool,
    ) -> Result<Option<Value>> {
        let site = self.site(expr)?;
        let read = |b: &mut Self, ctx: &mut Context, input, required| -> Result<Option<Value>> {
            let value = b.instance_value(ctx, expr, input, site.resolution, required)?;
            let (Some(value), Some(ty)) = (value, site.narrowed) else {
                return Ok(value);
            };
            let target = b.shapes.resolved_binding(ty)?.carrier;
            // A guard can select a tagged payload or remove absence. It cannot
            // change an array's element layout or reinterpret another object.
            if perry_mir::value_tag(ctx, present_type(ctx, target)).is_some() {
                b.fit(ctx, value, target).map(Some)
            } else if value.get_type(ctx).deref(ctx).is::<JsonType>()
                && perry_mir::JsonSchema::supports_descriptor(ctx, target)
            {
                b.decode_json(ctx, value, target).map(Some)
            } else if perry_mir::absence(ctx, target).is_none() {
                b.defined(ctx, value).map(Some)
            } else {
                Ok(Some(value))
            }
        };
        self.with_runtime_site(expr, |builder| {
            let Some(identity) = site.function else {
                let value = read(builder, ctx, expected, required)?;
                return match value.filter(|_| site.protocol) {
                    Some(value) => builder.box_json(ctx, value).map(Some),
                    None => Ok(value),
                };
            };
            builder.discard_function_operand(ctx, expr)?;
            (required.then(|| builder.function_value(ctx, identity, None, expected))).transpose()
        })
        .map_err(|e| self.shapes.locations.annotate_expression(e, expr))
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
        if let Some([source]) = hir_compat::clone_arguments(expr) {
            let value = if matches!(site, Some(ResultType(Ty::DYNAMIC))) {
                self.dynamic_operand(ctx, source)?
            } else {
                self.expression_with(ctx, source, expected)?
            };
            return self.clone_structured_value(ctx, value).map(Some);
        }
        if let Expr::ObjectHasOwn(left, right)
        | Expr::In {
            property: left,
            object: right,
        } = expr
        {
            let native = matches!(site, Some(NativeSlot));
            let read = if native {
                Self::defined_operand
            } else {
                Self::dynamic_operand
            };
            let left = read(self, ctx, left)?;
            let right = read(self, ctx, right)?;
            let inherited = matches!(expr, Expr::In { .. });
            let (object, key) = if inherited {
                (right, left)
            } else {
                (left, right)
            };
            if native {
                return Ok(Some(self.emit_value(
                    perry_mir::ArrayPresentOp::new(ctx, object, key),
                    ctx,
                )));
            }
            let inherited = self.boolean(ctx, inherited);
            return self
                .guest_intrinsic(
                    ctx,
                    Intrinsic::JsonHasProperty,
                    vec![object, key, inherited],
                )
                .map(Some);
        }
        match site {
            None
            | Some(
                Accessor(_)
                | VariantTags(_)
                | MissingProperty
                | DynamicMember(_)
                | DisplayException { .. },
            ) => {}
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
            let name = self.string(ctx, lookup.name);
            let required = self.boolean(ctx, lookup.required);
            return self.call_instance(ctx, target, &[name, required]);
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
        if let Some(reference) = hir_compat::Reference::of(expr) {
            return self.reference(ctx, expr, reference, site);
        }
        let value = match expr {
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object)
                if let Some(Accessor(MemberCall::Get(id))) = site =>
            {
                let object = self.expression(ctx, object)?;
                self.map_text(ctx, object, Absent::text, |b, ctx, object| {
                    let primitive = b.read_accessor(ctx, object, id)?;
                    b.display_as(ctx, primitive, coerce::DisplayMode::String)
                })?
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
        let present = present_type(ctx, produced);
        let Some(element) = perry_mir::typed::<ArrayType>(ctx, storage) else {
            return Ok(array);
        };
        if present == storage || !present.deref(ctx).is::<ArrayType>() {
            return Ok(array);
        }
        let element = element.deref(ctx).element();
        let target = perry_mir::optional_parts(ctx, produced).map_or(storage, |(_, states)| {
            perry_mir::OptionalType::get_with(ctx, storage, states).into()
        });
        self.map_present(
            ctx,
            array,
            target,
            |b, ctx, state| b.absent_literal(ctx, state, Some(target)),
            |b, ctx, array| {
                use crate::lower::control_flow::{ArrayOutput, Holes, Input};
                let source = Input::Array(array, Holes::Dense);
                let stored = b.collect_items(ctx, source, |b, ctx, item, _, _| {
                    b.fit(ctx, item, element).map(ArrayOutput::Item)
                })?;
                b.fit(ctx, stored, target)
            },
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
            (Super(SuperPlan::Construct), _)
                if let Some(args) = hir_compat::super_arguments(expr) =>
            {
                let BodyOwner::Function(id) = self.frame.owner else {
                    bail_internal!("super outside constructor")
                };
                let Body::Constructor(class, _) = self.signature(id)?.body else {
                    bail_internal!("super outside constructor")
                };
                let This::Derived { allocation, slot } = self.frame.this else {
                    bail_internal!("super outside derived constructor")
                };
                let env = self.frame.class_env()?;
                let constructor = self.json_get(ctx, env, "class");
                let base = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![constructor]);
                let packed = self.pack_arguments(ctx, args)?;
                let instance =
                    self.dispatch_packed(ctx, base, packed, Invocation::Super(allocation))?;
                let current = self.load(ctx, slot)?;
                let missing = self.absence_match(ctx, current, Absence::Undefined)?;
                let duplicate = self.not(ctx, missing);
                let message = "Super constructor may only be called once";
                self.raise_if(ctx, duplicate, ErrorKind::ReferenceError, message);
                self.store(ctx, slot, instance);
                self.initialize_class_fields(ctx, instance, class)?;
                instance
            }
            (Super(home), _) if let Some(member) = hir_compat::super_member(expr) => {
                use hir_compat::SuperAccess;
                let (home, receiver) = if let Some((home, receiver)) = member.home {
                    let receiver = self.dynamic_operand(ctx, receiver)?;
                    (self.dynamic_operand(ctx, home)?, receiver)
                } else if let SuperPlan::Static(id) = home {
                    let class = &self.shapes.specialization.bodies.classes[id];
                    let constructor = if class.per_evaluation {
                        let env = self.frame.class_env()?;
                        self.json_get(ctx, env, "class")
                    } else {
                        self.class_object(ctx, class)?
                    };
                    (constructor, constructor)
                } else {
                    let env = self.frame.class_env()?;
                    let class = self.json_get(ctx, env, "class");
                    let this = self.class_this(ctx)?;
                    (
                        self.json_get(ctx, class, "prototype"),
                        self.box_json(ctx, this)?,
                    )
                };
                let key = self.member_key(ctx, member.key)?;
                let base = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![home]);
                let value = if let SuperAccess::Set(rhs) = member.access {
                    let value = self.dynamic_operand(ctx, rhs)?;
                    self.runtime_call(ctx, Runtime::SetSuper, &[base, key, value, receiver])?
                } else {
                    let key = self.primitive_operand(ctx, key, "string")?;
                    self.runtime_call(ctx, Runtime::OrdinaryGet, &[base, key, receiver])?
                }
                .ok_or_else(|| internal!("missing super member operation"))?;
                if let SuperAccess::Call(args) = member.access {
                    let packed = self.pack_arguments(ctx, Arguments::Plain(args))?;
                    self.dispatch_packed(ctx, value, packed, Invocation::Call(Some(receiver)))?
                } else {
                    value
                }
            }
            (ResolvedIntrinsic(op), Expr::Call { args, .. }) => {
                return self.bridged_intrinsic(ctx, op, args);
            }
            (Generator { driver }, Expr::LinkGeneratorPrototype { obj, .. }) => {
                self.generator_object(ctx, obj, driver)?
            }
            (Literal(value), _) => return self.source_operand(ctx, value, expected, required),
            (Regex(None), _) => {
                let args = constructors::regexp(expr)
                    .ok_or_else(|| internal!("missing RegExp operands"))?;
                let pattern = args
                    .pattern
                    .map(|expr| self.expression(ctx, expr))
                    .transpose()?;
                let flags = args
                    .flags
                    .map(|expr| self.expression(ctx, expr))
                    .transpose()?;
                for extra in args.extra {
                    self.effect(ctx, extra)?;
                }
                let pattern = if let Some(value) = pattern
                    && kind(ctx, value)? == Kind::Regex
                {
                    if flags.is_none() {
                        return Ok(Some(if args.construct {
                            self.intrinsic(ctx, Intrinsic::RegexClone, vec![value])
                        } else {
                            value
                        }));
                    }
                    self.intrinsic(ctx, Intrinsic::RegexSource, vec![value])
                } else {
                    self.regex_text(ctx, pattern)?
                };
                let flags = self.regex_text(ctx, flags)?;
                self.intrinsic(ctx, Intrinsic::RegexCompile, vec![pattern, flags])
            }
            (Regex(Some(literal)), _) => {
                let args = constructors::regexp(expr);
                for arg in args.into_iter().flat_map(|args| args.operands()) {
                    self.effect(ctx, arg)?;
                }
                let global = literal.parsed(ctx)?.global();
                let template =
                    self.emit_value(perry_mir::RegexConstOp::from_literal(ctx, literal), ctx);
                if global {
                    self.intrinsic(ctx, Intrinsic::RegexClone, vec![template])
                } else {
                    template
                }
            }
            (ClassValue(id, member), _) if let Some((_, op)) = hir_compat::class_op(expr) => {
                use hir_compat::ClassOp::*;
                let source = &self.shapes.specialization.bodies.classes[id];
                let own = crate::source::ClassId(source.declaration.id);
                if let StaticField(key, value) = op {
                    let class = self.class_object(ctx, source)?;
                    let value = self.dynamic_operand(ctx, value)?;
                    self.define_field(ctx, source, class, key, value)?;
                    return Ok(None);
                }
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
                        let binding = self.local_binding(ctx, owner)?;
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
                            step => {
                                self.effect(ctx, step)?;
                            }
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
            (DynamicData(_), Expr::JsonParse(text)) => self.parse_json_text(ctx, text, expected)?,
            (Boxed { arm, env }, _) => self.boxed_function(ctx, arm, env)?,
            (ResultType(ty) | TypedArray(ty), _) => {
                let spread = matches!(expr, Expr::ObjectSpread { .. });
                let dynamic_aggregate = ty == Ty::DYNAMIC
                    && matches!(
                        expr,
                        Expr::ObjectSpread { .. }
                            | Expr::Array(..)
                            | Expr::ArraySpread(_)
                            | Expr::New { .. }
                    );
                let ty = match expected {
                    Some(context)
                        if spread && collections::iterable_record(ctx, context).is_some() =>
                    {
                        bail_diag!(
                            codes::TYPE_MISMATCH,
                            "a plain object cannot initialize a Map or Set"
                        )
                    }
                    Some(context)
                        if !(dynamic_aggregate || self.shapes.types.source.is_promise_ty(ty))
                            && matches!(
                                Kind::of(ctx, present_type(ctx, context)),
                                Some(
                                    Kind::Record
                                        | Kind::Callable
                                        | Kind::Variant
                                        | Kind::ValueUnion
                                        | Kind::Array
                                )
                            ) =>
                    {
                        context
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
            (DivergingArgument(index), expr) => {
                let call = crate::source::SourceCall::of(expr)
                    .ok_or_else(|| internal!("missing source call for diverging argument"))?;
                if let crate::source::Callee::Value(callee) = call.callee {
                    self.discard_function_operand(ctx, callee)?;
                }
                for (i, (arg, spread)) in Arguments::expand(call.args).enumerate() {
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
            (site @ (Call(target) | Forward { target, .. }), expr) => {
                let call = site
                    .source_call(expr)
                    .ok_or_else(|| internal!("solved call requires a call expression"))?;
                return self.invoke_site(ctx, target, call);
            }
            (Promise { promise, executor }, Expr::New { args, .. }) => {
                self.new_promise(ctx, promise, executor, args)?
            }
            (DynamicAwait(target), Expr::Await(operand, _)) => {
                let value = self.expression(ctx, operand)?;
                let value = self.box_json(ctx, value)?;
                let input = self.intrinsic(ctx, Intrinsic::JsonPromiseOrigin, vec![value]);
                let plain = self.absence_match(ctx, input, Absence::Both)?;
                let ty = JsonType::get(ctx).into();
                self.choose(
                    ctx,
                    ty,
                    plain,
                    |b, ctx| {
                        let promise = b.assimilate(ctx, target, value, None)?;
                        b.adopt(ctx, promise)
                    },
                    |b, ctx| {
                        let native = b.defined(ctx, input)?;
                        b.adopt(ctx, native)?;
                        Ok(b.intrinsic(ctx, Intrinsic::JsonPromiseValue, vec![value]))
                    },
                )?
            }
            (ReadFile { text }, Expr::Call { args, .. }) => self.read_file(ctx, args, text)?,
            (CollectionNew(storage, init), Expr::Call { args, .. }) => {
                use crate::engine::solve::{CollectionInit, CollectionStorage};
                use crate::source::CollectionKind;
                let out = match storage {
                    CollectionStorage::Weak(kind) => self.intrinsic(
                        ctx,
                        match kind {
                            CollectionKind::Map => Intrinsic::WeakNew,
                            CollectionKind::Set => Intrinsic::WeakSetNew,
                        },
                        vec![],
                    ),
                    CollectionStorage::Entries(ty) => {
                        let carrier = self.shapes.resolved_binding(ty)?.carrier;
                        let layout = self
                            .shapes
                            .collection_box(ctx, carrier)
                            .ok_or_else(|| internal!("expected a collection layout"))?;
                        let layout = expected
                            .filter(|_| matches!(init, CollectionInit::Contextual))
                            .and_then(|ty| {
                                self.shapes
                                    .boxed_collection(ctx, ty, layout.fields.entry_kind())
                            })
                            .unwrap_or(layout);
                        self.alloc_collection_box(ctx, layout)
                    }
                };
                if let CollectionInit::Populate(target) = init {
                    CallTarget::Method(FunctionTarget::Direct(target)).invoke(
                        self,
                        ctx,
                        None,
                        Some(out),
                        crate::lower::calls::CallArguments::Expressions(Arguments::Plain(args)),
                    )?;
                }
                out
            }
            (TimerStart { helper }, Expr::Call { args, .. }) => self.start_timer(
                ctx,
                self.signatures.solved.helper(HelperId::Timer(helper))?,
                args,
            )?,
            (TimerClear { arg_ty }, Expr::Call { args, .. }) => {
                self.clear_timer_args(ctx, arg_ty.is_some_and(|t| t.absence().is_none()), args)?;
                if !required {
                    return Ok(None);
                }
                self.absent_literal(ctx, Absent::Undefined, expected)?
            }
            (Static(method), Expr::Call { args, .. }) => {
                self.static_call(ctx, method, args, expected)?
            }
            (UsingCheck, _) if !required => return Ok(None),
            (Import(id, kind), _) => return self.import_call(ctx, id, kind, expr),
            (ClassNew(id), Expr::New { .. } | Expr::NewDynamic { .. }) => {
                if let Expr::NewDynamic { callee, .. } = expr {
                    self.effect(ctx, callee)?;
                }
                let class = &self.shapes.specialization.bodies.classes[id];
                self.class_new(ctx, class, expr)?
            }
            (NullishReceiver | ZeroSizedFieldSet, _)
                if let Some(reference) = hir_compat::Reference::of(expr) =>
            {
                for operand in reference.operands() {
                    self.discard_function_operand(ctx, operand)?;
                }
                if matches!(site, NullishReceiver) {
                    return Ok(Some(self.raise_error(
                        ctx,
                        ErrorKind::TypeError,
                        "Cannot access a property of null or undefined",
                    )));
                }
                return if required {
                    self.absent_literal(ctx, Absent::Undefined, expected)
                        .map(Some)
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
                NativeSlot,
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
            (NativeSlot, Expr::PrivateGuard { object, .. }) => {
                self.expression_with(ctx, object, expected)?
            }
            (FoldBool(value), Expr::NativeMethodCall { args, .. } | Expr::Call { args, .. }) => {
                for arg in args {
                    self.discard_function_operand(ctx, arg)?;
                }
                self.boolean(ctx, value)
            }
            (FoldBool(value), Expr::Compare { left, right, .. } | Expr::ObjectIs(left, right)) => {
                self.discard_function_operand(ctx, left)?;
                self.discard_function_operand(ctx, right)?;
                self.boolean(ctx, value)
            }
            (FixedTypeOf(tag), Expr::TypeOf(operand)) => {
                self.discard_function_operand(ctx, operand)?;
                self.string(ctx, tag.name())
            }
            (
                FunctionEquality { ty, shared },
                Expr::Compare {
                    op, left, right, ..
                },
            ) => self.function_comparison(ctx, op, [left, right], [ty, shared])?,
            (FunctionEquality { ty, shared }, Expr::ObjectIs(left, right)) => {
                self.function_comparison(ctx, &CompareOp::Eq, [left, right], [ty, shared])?
            }
            (
                Primitive {
                    conversions,
                    result,
                },
                Expr::Binary {
                    op, left, right, ..
                },
            ) => self.binary_expression(ctx, op, [left, right], conversions, result)?,
            (
                Primitive { conversions, .. },
                Expr::Compare {
                    op, left, right, ..
                },
            ) => self.comparison(ctx, op, [left, right], conversions)?,
            (Primitive { conversions, .. }, Expr::Unary { op, operand }) => {
                self.unary(ctx, op, operand, conversions)?
            }

            _ => bail_internal!("solved operation does not match its source expression"),
        };
        Ok(Some(result))
    }
}
