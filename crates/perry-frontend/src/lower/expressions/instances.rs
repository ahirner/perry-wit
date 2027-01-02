//! Lower a solved operation at its lexical expression.
use super::*;
use crate::engine::decisions::{
    CallTarget, FunctionTarget, HelperId, MemberCall, SiteEntry, SiteResolution, SuperPlan,
};
use crate::engine::types::Ty;
use crate::lower::frame::Heritage;
use crate::source::constructors;
use perry_input::services::Runtime;

impl<'s> FunctionBuilder<'s, '_> {
    fn regex_text(&mut self, value: Option<Value>) -> Result<Value> {
        let Some(value) = value else {
            return Ok(self.mir.string(self.ctx, ""));
        };
        if Kind::of(self.ctx, value.get_type(self.ctx)) == Some(Kind::String) {
            return Ok(value);
        }
        let undefined = self.absence_match(value, Absence::Undefined)?;
        self.choose_string(
            undefined,
            |b| Ok(b.mir.string(b.ctx, "")),
            |b| b.display(value),
        )
    }

    pub(in crate::lower) fn site(&self, expr: &Expr) -> Result<SiteEntry> {
        self.definitions.plan.instances.site(self.frame.owner, expr)
    }

    /// The type of an operand that can only be one capture-free function.
    pub(in crate::lower) fn static_type(&self, expr: &Expr) -> Result<Option<TypeHandle>> {
        let function = self.site(expr)?.function;
        Ok(function.and_then(|identity| self.shapes.static_function(self.ctx, identity)))
    }

    pub(in crate::lower) fn with_runtime_site<T>(
        &mut self,
        expr: &Expr,
        apply: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let site = self.definitions.plan.instances.expressions().index(expr);
        let previous = std::mem::replace(&mut self.runtime_site, site);
        let value = apply(self);
        self.runtime_site = previous;
        value
    }

    pub(in crate::lower) fn instance_operand(
        &mut self,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        demand: Demand,
    ) -> Result<Option<Value>> {
        let site = self.site(expr)?;
        let read = |b: &mut Self, input| -> Result<Option<Value>> {
            let value = b.instance_value(expr, input, site.resolution, demand)?;
            let (Some(value), Some(ty)) = (value, site.narrowed) else {
                return Ok(value);
            };
            if ty == Ty::NEVER {
                return Ok(Some(b.never_value()));
            }
            let target = b.shapes.resolved_binding(ty)?.carrier;
            if value.get_type(b.ctx).deref(b.ctx).is::<JsonType>()
                || perry_mir::value_tag(b.ctx, present_type(b.ctx, target)).is_some()
            {
                b.fit(value, target).map(Some)
            } else if perry_mir::absence(b.ctx, target).is_none() {
                b.defined(value).map(Some)
            } else {
                Ok(Some(value))
            }
        };
        self.with_runtime_site(expr, |builder| {
            let Some(identity) = site.function else {
                let value = read(builder, expected)?;
                return match value.filter(|_| site.protocol) {
                    Some(value) => builder.box_json(value).map(Some),
                    None => Ok(value),
                };
            };
            builder.discard_function_operand(expr)?;
            match demand {
                Demand::Value => (builder.function_value(identity, None, expected)).map(Some),
                Demand::Effect => Ok(None),
            }
        })
        .map_err(|e| self.shapes.locations.annotate_expression(e, expr))
    }

    fn running_class(
        &mut self,
        class: &'s crate::engine::program::InstanceClass<'s>,
    ) -> Result<Value> {
        if class.per_evaluation {
            let env = self.frame.class_env()?;
            Ok(self.json_get(env, "class"))
        } else {
            self.class_object(class)
        }
    }

    pub(in crate::lower) fn instance_value(
        &mut self,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        site: Option<SiteResolution>,
        demand: Demand,
    ) -> Result<Option<Value>> {
        use SiteResolution::*;
        if let Some(source) = hir_compat::clone_source(expr) {
            if matches!(site, Some(ResultType(Ty::DYNAMIC))) {
                let value = self.dynamic_operand(source)?;
                return self.runtime_call(Runtime::CloneData, &[value]);
            }
            let value = self.expression_with(source, expected)?;
            return self.clone_layout(value).map(Some);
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
            let left = read(self, left)?;
            let right = read(self, right)?;
            let inherited = matches!(expr, Expr::In { .. });
            let (object, key) = if inherited {
                (right, left)
            } else {
                (left, right)
            };
            if native {
                return Ok(Some(self.mir.emit_value(
                    perry_mir::ArrayPresentOp::new(self.ctx, object, key),
                    self.ctx,
                )));
            }
            let inherited = self.mir.boolean(self.ctx, inherited);
            return self
                .guest_intrinsic(Intrinsic::JsonHasProperty, vec![object, key, inherited])
                .map(Some);
        }
        match site {
            None
            | Some(
                Accessor(_)
                | VariantTags(_)
                | MissingProperty
                | DynamicMember
                | DisplayException { .. },
            ) => {}
            Some(site) => {
                return self
                    .solved_value(expr, expected, site, demand)
                    .map_err(|error| match expr.byte_offset() {
                        Some(offset) => self.shapes.annotate_call(error, offset),
                        None => error,
                    });
            }
        };
        if let Some(target) = self.runtime_target(Runtime::GlobalBinding)
            && let Some(lookup) = hir_compat::GlobalLookup::of(expr)
        {
            let name = self.mir.string(self.ctx, lookup.name);
            let required = self.mir.boolean(self.ctx, lookup.required);
            return self.call_instance(target, &[name, required]);
        }
        if hir_compat::global_receiver(expr) {
            let global = self.mir.named_global_slot(
                self.ctx,
                "globalThis".into(),
                JsonType::get(self.ctx).into(),
            )?;
            return self.mir.load(self.ctx, global).map(Some);
        }
        if let Expr::IndexGet { object, .. } = expr
            && let Some(pattern) = self.frame.pattern(object)
        {
            if demand == Demand::Effect {
                return Ok(None);
            }
            return self.dynamic_value(pattern.input).map(Some);
        }
        if let Some(class) = perry_input::builtin::builtin_prototype(expr) {
            let name = self.mir.string(self.ctx, class);
            return Ok(Some(
                self.intrinsic(Intrinsic::JsonBuiltinPrototype, vec![name]),
            ));
        }
        if let Some(reference) = hir_compat::Reference::of(expr) {
            return self.reference(expr, reference, site);
        }
        let value = match expr {
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object)
                if let Some(Accessor(MemberCall::Get(id))) = site =>
            {
                let object = self.expression(object)?;
                self.map_text(object, Absent::text, |b, object| {
                    let primitive = b.read_accessor(object, id)?;
                    b.display_as(primitive, carriers::DisplayMode::String)
                })?
            }
            // Each evaluation of a class definition creates its class object, as the solver types.
            Expr::ClassIsFirstEvaluation { value, .. } => {
                self.discard_function_operand(value)?;
                self.mir.boolean(self.ctx, false)
            }
            _ => return self.source_operand(expr, expected, demand),
        };
        Ok(Some(value))
    }

    /// The new array `array` as its storage `storage` holds it: a built-in creates the array
    /// with the elements it produces, and code that writes others into it reads a copy whose
    /// element type also takes those. A storage that may be absent holds the present array.
    fn stored_array(&mut self, array: Value, storage: TypeHandle) -> Result<Value> {
        let produced = array.get_type(self.ctx);
        let storage = present_type(self.ctx, storage);
        let present = present_type(self.ctx, produced);
        let Some(element) = perry_mir::typed::<ArrayType>(self.ctx, storage) else {
            return Ok(array);
        };
        if present == storage || !present.deref(self.ctx).is::<ArrayType>() {
            return Ok(array);
        }
        let element = element.deref(self.ctx).element();
        let target = perry_mir::optional_parts(self.ctx, produced)
            .map_or(storage, |(_, states)| {
                perry_mir::OptionalType::get_with(self.ctx, storage, states).into()
            });
        self.map_present(
            array,
            target,
            |b, state| b.absent_literal(state, Some(target)),
            |b, array| {
                use crate::lower::control_flow::{ArrayOutput, Holes, Input};
                let source = Input::Array(array, Holes::Dense);
                let stored = b.collect_items(source, |b, item, _, _| {
                    b.fit(item, element).map(ArrayOutput::Item)
                })?;
                b.intrinsic_void(VoidIntrinsic::JsonSpread, vec![stored, array]);
                b.fit(stored, target)
            },
        )
    }

    fn solved_value(
        &mut self,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        site: SiteResolution,
        demand: Demand,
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
                let constructor = self.json_get(env, "class");
                let base = self.intrinsic(Intrinsic::JsonGetPrototype, vec![constructor]);
                let packed = self.pack_arguments(args)?;
                let instance = self.dispatch_packed(base, packed, Invocation::Super(allocation))?;
                let current = self.mir.load(self.ctx, slot)?;
                let missing = self.absence_match(current, Absence::Undefined)?;
                let duplicate = self.not(missing);
                let message = "Super constructor may only be called once";
                self.raise_if(duplicate, ErrorKind::ReferenceError, message);
                self.mir.store(self.ctx, slot, instance);
                self.initialize_class_fields(instance, class)?;
                instance
            }
            (Super(home), _) if let Some(member) = hir_compat::super_member(expr) => {
                use hir_compat::SuperAccess;
                let (home, receiver) = if let Some((home, receiver)) = member.home {
                    let receiver = self.dynamic_operand(receiver)?;
                    (self.dynamic_operand(home)?, receiver)
                } else if let SuperPlan::Static(id) = home {
                    let class = &self.definitions.plan.bodies.classes[id];
                    let constructor = self.running_class(class)?;
                    (constructor, constructor)
                } else {
                    let env = self.frame.class_env()?;
                    let class = self.json_get(env, "class");
                    let this = self.class_this()?;
                    (self.json_get(class, "prototype"), self.box_json(this)?)
                };
                let key = self.member_key(member.key)?;
                let base = self.intrinsic(Intrinsic::JsonGetPrototype, vec![home]);
                let value = if let SuperAccess::Set(rhs) = member.access {
                    let value = self.dynamic_operand(rhs)?;
                    self.runtime_call(Runtime::SetSuper, &[base, key, value, receiver])?
                } else {
                    let key = self.primitive_operand(key, "string")?;
                    self.runtime_call(Runtime::OrdinaryGet, &[base, key, receiver])?
                }
                .ok_or_else(|| internal!("missing super member operation"))?;
                if let SuperAccess::Call(args) = member.access {
                    let packed = self.pack_arguments(Arguments::Plain(args))?;
                    self.dispatch_packed(value, packed, Invocation::Call(Some(receiver)))?
                } else {
                    value
                }
            }
            (ResolvedIntrinsic(op), Expr::Call { args, .. }) => {
                return self.bridged_intrinsic(op, args);
            }
            (Generator { driver }, Expr::LinkGeneratorPrototype { obj, .. }) => {
                self.generator_object(obj, driver)?
            }
            (Literal(value), _) => return self.source_operand(value, expected, demand),
            (Regex(None), _) => {
                let args = constructors::regexp(expr)
                    .ok_or_else(|| internal!("missing RegExp operands"))?;
                let pattern = args.pattern.map(|expr| self.expression(expr)).transpose()?;
                let flags = args.flags.map(|expr| self.expression(expr)).transpose()?;
                for extra in args.extra {
                    self.effect(extra)?;
                }
                let pattern = if let Some(value) = pattern
                    && Kind::of(self.ctx, value.get_type(self.ctx)) == Some(Kind::Regex)
                {
                    if flags.is_none() {
                        return Ok(Some(if args.construct {
                            self.intrinsic(Intrinsic::RegexClone, vec![value])
                        } else {
                            value
                        }));
                    }
                    self.intrinsic(Intrinsic::RegexSource, vec![value])
                } else {
                    self.regex_text(pattern)?
                };
                let flags = self.regex_text(flags)?;
                self.intrinsic(Intrinsic::RegexCompile, vec![pattern, flags])
            }
            (Regex(Some(literal)), _) => {
                let args = constructors::regexp(expr);
                for arg in args.into_iter().flat_map(|args| args.operands()) {
                    self.effect(arg)?;
                }
                let global = literal.parsed(self.ctx)?.global();
                let template = self.mir.emit_value(
                    perry_mir::RegexConstOp::from_literal(self.ctx, literal),
                    self.ctx,
                );
                if global {
                    self.intrinsic(Intrinsic::RegexClone, vec![template])
                } else {
                    template
                }
            }
            (ClassValue(id, member), _) if let Some((_, op)) = hir_compat::class_op(expr) => {
                use hir_compat::ClassOp::*;
                let source = &self.definitions.plan.bodies.classes[id];
                let own = crate::source::ClassId(source.declaration.id);
                if let StaticField(key, value) = op {
                    let class = self.class_object(source)?;
                    let value = self.dynamic_operand(value)?;
                    self.define_field(source, class, key, value)?;
                    return Ok(None);
                }
                if let (Some(arm), Member(key, _, is_static, kind)) = (member, op) {
                    let key = self.dynamic_operand(key)?;
                    let key = self.property_key(key)?;
                    let member = crate::lower::frame::ComputedMember {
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
                        let class = self.class_object(source)?;
                        let env = self.shared_class_environment(own.0)?;
                        self.computed_member(class, env, member)?;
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
                        (Some(parent), _) => Some(self.heritage(parent)?),
                        (None, Some(id)) => {
                            let parent = &self.definitions.plan.bodies.classes[id];
                            Some(Heritage::Class(self.class_object(parent)?))
                        }
                        (None, None) => None,
                    };
                    let env = self.intrinsic(Intrinsic::JsonObject, vec![]);
                    let class = self.new_class(source, env, parent)?;
                    // Methods and static blocks can capture the class's own lexical binding.
                    if let Some(owner) = statics.owner {
                        let binding = self.local_binding(owner)?;
                        self.assign_local(binding, class)?;
                    }
                    self.write_class_captures(env, captures)?;
                    // The definition reads the variables of the defining function from this
                    // evaluation's class environment.
                    let outer = self.frame.class_environment.replace((own, env));
                    // The steps compute the keys of computed fields, which this evaluation's
                    // class environment keeps.
                    for step in statics.definition_steps {
                        match step {
                            Expr::StaticFieldSet { field_name, .. } => {
                                self.class_slot(env, field_name, step)?;
                            }
                            step => {
                                self.effect(step)?;
                            }
                        }
                    }
                    if let Some(members) = self.frame.class_members.remove(&own) {
                        for member in members {
                            self.computed_member(class, env, member)?;
                        }
                    }
                    self.initialize_statics(source, class, env, statics)?;
                    self.frame.class_environment = outer;
                    class
                } else if let Home(_) = op {
                    self.running_class(source)?
                } else {
                    self.class_object(source)?
                };
                if let Parent(parent) = op {
                    let heritage = self.heritage(parent)?;
                    self.inherit(class, heritage)?;
                    return Ok(None);
                }
                if let Home(false) = op {
                    self.json_get(class, "prototype")
                } else {
                    class
                }
            }
            (Environment(value), _) => self.closure_value(value, expected)?,
            (Boxed { arm, env }, _) => self.boxed_function(arm, env)?,
            (ResultType(_), _) if hir_compat::parses_json(expr) => {
                return self.source_operand(expr, expected, demand);
            }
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
                        if spread && shapes::iterable_record(self.ctx, context).is_some() =>
                    {
                        bail_diag!(
                            codes::TYPE_MISMATCH,
                            "a plain object cannot initialize a Map or Set"
                        )
                    }
                    Some(context)
                        if !(dynamic_aggregate || self.shapes.types.source.is_promise_ty(ty))
                            && match Kind::of(self.ctx, present_type(self.ctx, context)) {
                                Some(
                                    Kind::Record | Kind::Callable | Kind::Variant | Kind::Array,
                                ) => true,
                                Some(Kind::ValueUnion) => !spread,
                                _ => false,
                            } =>
                    {
                        context
                    }
                    _ => self.shapes.resolved_binding(ty)?.carrier,
                };
                let value = self.source_operand(expr, Some(ty), demand)?;
                return match value {
                    Some(array) if matches!(site, TypedArray(_)) => {
                        self.stored_array(array, ty).map(Some)
                    }
                    other => Ok(other),
                };
            }
            (DivergingArgument(index), expr) => {
                let call = crate::source::SourceCall::of(expr)
                    .ok_or_else(|| internal!("missing source call for diverging argument"))?;
                if let crate::source::Callee::Value(callee) = call.callee {
                    self.discard_function_operand(callee)?;
                }
                for (i, (arg, spread)) in Arguments::expand(call.args).enumerate() {
                    if i == index {
                        return self.instance_operand(arg, expected, demand);
                    }
                    if spread {
                        self.call_spread_input(arg, None)?;
                    } else {
                        self.discard_function_operand(arg)?;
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
                let receiver = self.defined_operand(object)?;
                return self.invoke(
                    target,
                    None,
                    Some(receiver),
                    crate::lower::signature::CallArguments::Expressions(Arguments::Plain(args)),
                );
            }
            (site @ (Call(target) | Forward { target, .. }), expr) => {
                let call = site
                    .source_call(expr)
                    .ok_or_else(|| internal!("solved call requires a call expression"))?;
                return self.invoke_site(target, call);
            }
            (Promise { promise, executor }, Expr::New { args, .. }) => {
                self.new_promise(promise, executor, args)?
            }
            (DynamicAwait(target), Expr::Await(operand, _)) => {
                let value = self.expression(operand)?;
                let value = self.box_json(value)?;
                let input = self.intrinsic(Intrinsic::JsonPromiseOrigin, vec![value]);
                let plain = self.absence_match(input, Absence::Both)?;
                let ty = JsonType::get(self.ctx).into();
                self.choose(
                    ty,
                    plain,
                    |b| {
                        let promise = b.assimilate(target, value, None)?;
                        b.adopt(promise)
                    },
                    |b| {
                        let native = b.defined(input)?;
                        b.adopt(native)?;
                        Ok(b.intrinsic(Intrinsic::JsonPromiseValue, vec![value]))
                    },
                )?
            }
            (ReadFile { text }, Expr::Call { args, .. }) => self.read_file(args, text)?,
            (CollectionNew(storage, init), Expr::Call { args, .. }) => {
                use crate::engine::decisions::{CollectionInit, CollectionStorage};
                use crate::source::CollectionKind;
                let out = match storage {
                    CollectionStorage::Weak(kind) => self.intrinsic(
                        match kind {
                            CollectionKind::Map => Intrinsic::WeakNew,
                            CollectionKind::Set => Intrinsic::WeakSetNew,
                        },
                        vec![],
                    ),
                    CollectionStorage::Entries(ty) => {
                        let carrier = self.shapes.resolved_binding(ty)?.carrier;
                        let layout = shapes::CollectionLayout::of(self.ctx, carrier)
                            .ok_or_else(|| internal!("expected a collection layout"))?;
                        let layout = expected
                            .filter(|_| matches!(init, CollectionInit::Contextual))
                            .and_then(|ty| shapes::CollectionLayout::of(self.ctx, ty))
                            .filter(|known| known.fields.entry_kind() == layout.fields.entry_kind())
                            .unwrap_or(layout);
                        self.alloc_collection_box(layout)
                    }
                };
                if let CollectionInit::Populate(target) = init {
                    self.invoke(
                        CallTarget::Method(FunctionTarget::Direct(target)),
                        None,
                        Some(out),
                        crate::lower::signature::CallArguments::Expressions(Arguments::Plain(args)),
                    )?;
                }
                out
            }
            (TimerStart { helper }, Expr::Call { args, .. }) => self.start_timer(
                self.definitions.solved.helper(HelperId::Timer(helper))?,
                args,
            )?,
            (TimerClear { arg_ty }, Expr::Call { args, .. }) => {
                self.clear_timer_args(arg_ty.is_some_and(|t| t.absence().is_none()), args)?;
                if demand == Demand::Effect {
                    return Ok(None);
                }
                self.absent_literal(Absent::Undefined, expected)?
            }
            (Static(method), Expr::Call { args, .. }) => {
                self.static_call(method, args, expected)?
            }
            (UsingCheck, _) if demand == Demand::Effect => return Ok(None),
            (Import(id, kind), _) => return self.import_call(id, kind, expr),
            (ClassNew(id), Expr::New { .. } | Expr::NewDynamic { .. }) => {
                if let Expr::NewDynamic { callee, .. } = expr {
                    self.effect(callee)?;
                }
                let class = &self.definitions.plan.bodies.classes[id];
                self.class_new(class, expr)?
            }
            (ZeroSizedFieldSet, _)
                if let Some(hir_compat::Reference {
                    object,
                    key,
                    access: hir_compat::Access::Assign(value),
                }) = hir_compat::Reference::of(expr) =>
            {
                let receiver = self.expression(object)?;
                if let Some(key) = key.expression() {
                    self.discard_function_operand(key)?;
                }
                let function = match self.static_type(value)? {
                    Some(ty) => Some(self.expression_with(value, Some(ty))?),
                    None => {
                        self.discard_function_operand(value)?;
                        None
                    }
                };
                // PutValue checks the base after evaluating the RHS.
                let object = self.defined(receiver)?;
                if let hir_compat::MemberKey::Named(name, _) = key
                    && let Some(function) = function
                    && self.unstored(object, name) == Some(function.get_type(self.ctx))
                {
                    let set = FieldSetOp::new(self.ctx, object, name.to_owned(), function);
                    self.mir.emit(set, self.ctx);
                }
                return match demand {
                    Demand::Value => (self.absent_literal(Absent::Undefined, expected)).map(Some),
                    Demand::Effect => Ok(None),
                };
            }
            (NullishReceiver, _) if let Some(reference) = hir_compat::Reference::of(expr) => {
                for operand in reference.operands() {
                    self.discard_function_operand(operand)?;
                }
                return Ok(Some(self.raise_error(
                    ErrorKind::TypeError,
                    "Cannot access a property of null or undefined",
                )));
            }
            (Selected(arm), _)
                if let Some((effect, operand)) =
                    crate::engine::iteration::selected_operand(expr, arm) =>
            {
                if let Some(effect) = effect {
                    self.effect(effect)?;
                }
                return self.instance_operand(operand, expected, demand);
            }
            (Local(id), _) => self.load_local(id)?,
            (
                FoldBool(value),
                Expr::ArrayIsArray(operand)
                | Expr::InstanceOf { expr: operand, .. }
                | Expr::PrivateBrandCheck {
                    object: operand, ..
                },
            ) => {
                self.discard_function_operand(operand)?;
                self.mir.boolean(self.ctx, value)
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
                let record = self.expression(object)?;
                let key = perry_hir::private_names::private_value_key(*class_id, field_name);
                let present = FieldPresentOp::new(self.ctx, record, key).to_diag(self.ctx)?;
                self.mir.emit_value(present, self.ctx)
            }
            (NativeSlot, Expr::PrivateGuard { object, .. }) => {
                self.expression_with(object, expected)?
            }
            (FoldBool(value), Expr::NativeMethodCall { args, .. } | Expr::Call { args, .. }) => {
                for arg in args {
                    self.discard_function_operand(arg)?;
                }
                self.mir.boolean(self.ctx, value)
            }
            (FoldBool(value), Expr::Compare { left, right, .. } | Expr::ObjectIs(left, right)) => {
                self.discard_function_operand(left)?;
                self.discard_function_operand(right)?;
                self.mir.boolean(self.ctx, value)
            }
            (FixedTypeOf(tag), Expr::TypeOf(operand)) => {
                self.discard_function_operand(operand)?;
                self.mir.string(self.ctx, tag.name())
            }
            (
                FunctionEquality { ty, shared },
                Expr::Compare {
                    op, left, right, ..
                },
            ) => self.function_comparison(op, [left, right], [ty, shared])?,
            (FunctionEquality { ty, shared }, Expr::ObjectIs(left, right)) => {
                self.function_comparison(&CompareOp::Eq, [left, right], [ty, shared])?
            }
            (
                Primitive {
                    conversions,
                    result,
                },
                Expr::Binary {
                    op, left, right, ..
                },
            ) => self.binary_expression(op, [left, right], conversions, result)?,
            (
                Primitive { conversions, .. },
                Expr::Compare {
                    op, left, right, ..
                },
            ) => self.comparison(op, [left, right], conversions)?,
            (Primitive { conversions, .. }, Expr::Unary { op, operand }) => {
                self.unary(op, operand, conversions)?
            }

            _ => bail_internal!("solved operation does not match its source expression"),
        };
        Ok(Some(result))
    }
}
