//! Functions of the runtime module, `runtime.ts`. Generated code calls them where a dynamic
//! value can reach guest code: a getter, a `toJSON` method or a conversion method. The Rust
//! runtime cannot make such calls, since the collector runs only at guest safe points.
use super::*;
use crate::engine::types::ExprIdx;

/// Declares [Runtime], each function by its name in `runtime.ts`.
macro_rules! runtime_functions {
    ($($(#[doc = $doc:literal])* $function:ident = $name:literal,)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub(crate) enum Runtime {
            $($(#[doc = $doc])* $function,)*
        }

        impl Runtime {
            pub(super) fn name(self) -> &'static str {
                match self {
                    $(Self::$function => $name,)*
                }
            }
        }
    };
}

runtime_functions! {
    Stringify = "stringify",
    GlobalBinding = "globalBinding",
    AssignGlobal = "assignGlobal",
    ReassignGlobal = "reassignGlobal",
    UpdateGlobal = "updateGlobal",
    /// `toPrimitive(value, hint)`, ToPrimitive with hint `"default"`, `"number"` or `"string"`.
    ToPrimitive = "toPrimitive",
    AssimilateThenable = "assimilateThenable",
    ReadPromise = "readPromise",
    PromiseResolve = "promiseResolve",
    PromiseAll = "promiseAll",
    PromiseRace = "promiseRace",
    AsyncGenerator = "asyncGenerator",
    /// `join(array, separator)`, Array.prototype.join.
    Join = "join",
    /// `defineProperty(target, key, attributes)`.
    DefineProperty = "defineProperty",
    /// `defineProperties(target, properties)`.
    DefineProperties = "defineProperties",
    /// `create(prototype, properties)`, Object.create.
    Create = "create",
    /// `assign(target, sources)`, Object.assign with its sources in an array.
    Assign = "assign",
    CopyProperties = "copyProperties",
    /// `argumentList(target, list)`, the callable check and CreateListFromArrayLike of
    /// `Function.prototype.apply`.
    ArgumentObject = "argumentObject",
    /// `openIterator(source, arrayLike)`, open a dynamic iterable or array-like.
    OpenIterator = "openIterator",
    /// `stepIterator(state, position)`, advance a dynamic iterator opened by `openIterator`.
    StepIterator = "stepIterator",
    /// `iteratorValue(state)`, read the current element from a dynamic iterator state.
    IteratorValue = "iteratorValue",
    /// `closeIterator(state, abrupt)`, close a dynamic iterator on early loop exit.
    CloseIterator = "closeIterator",
    /// `errorToString(error)`, Error.prototype.toString.
    ErrorToString = "errorToString",
    /// `stackAccessors()`, the getter and setter of an error's `stack`. The initializer calls it.
    StackAccessors = "stackAccessors",
    /// `overrides(members)`, the getters and setters `node --frozen-intrinsics` shows for the
    /// built-in prototypes' configurable data properties, which `members` lists. The initializer
    /// calls it, not guest code.
    Overrides = "overrides",
    /// `heritage(parent, constructor)`, the prototype that a class whose `extends` clause gives
    /// `parent` inherits, after ClassDefinitionEvaluation's checks.
    Heritage = "heritage",
    HasProperty = "hasProperty",
    GetOwnPropertyDescriptor = "objectGetOwnPropertyDescriptor",
    OrdinaryGet = "ordinaryGet",
    OrdinaryInstanceOf = "ordinaryInstanceOf",
    AssignProperty = "assignProperty",
    SetSuper = "setSuper",
}

impl Runtime {
    fn needs_date_conversion(self) -> bool {
        matches!(
            self,
            Self::ToPrimitive | Self::Join | Self::DefineProperty | Self::ErrorToString
        )
    }

    pub(crate) const fn implementation(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonHasProperty => Some(Self::HasProperty),
            JsonDescriptor => Some(Self::GetOwnPropertyDescriptor),
            JsonDefineProperty => Some(Self::DefineProperty),
            JsonDefineProperties => Some(Self::DefineProperties),
            JsonCreateWith => Some(Self::Create),
            JsonArrayJoin => Some(Self::Join),
            JsonErrorToString => Some(Self::ErrorToString),
            _ => None,
        }
    }

    pub(super) const fn for_intrinsic(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonString | JsonDisplay | JsonToNumber | JsonNumberCall => Some(Self::ToPrimitive),
            _ => Self::implementation(op),
        }
    }
}

/// Calls generated for a source expression or directly in a synthesized body.
pub(crate) type GeneratedCalls = std::collections::BTreeMap<(Option<ExprIdx>, Runtime), InstanceId>;

impl Runtime {
    pub(in crate::engine) fn generated(
        self,
        calls: &GeneratedCalls,
        site: Option<ExprIdx>,
    ) -> Option<InstanceId> {
        calls
            .get(&(site, self))
            .or_else(|| calls.get(&(None, self)))
            .copied()
    }
}

impl<'h> Solver<'h, '_> {
    /// Whether `caller` runs with native operations in place of runtime calls: a function of the
    /// runtime module other than a built-in member, which runs as source code does.
    pub(super) fn runs_natively(&self, caller: InstanceId) -> bool {
        let instance = &self.instances[caller];
        self.index.in_runtime(instance.template) && !instance.invocation.guest_member()
    }

    pub(super) fn demand_runtime(&mut self, caller: InstanceId, function: Runtime) -> Result<()> {
        self.record_runtime_call(caller, function, &[])
    }

    pub(super) fn record_runtime_call(
        &mut self,
        caller: InstanceId,
        function: Runtime,
        operands: &[Value],
    ) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        let (site, target) = self.plan_runtime_call(caller, function)?;
        self.apply_generated(caller, site, function, target, operands);
        Ok(())
    }

    pub(super) fn generated_site(&self, caller: InstanceId) -> Option<ExprIdx> {
        match self.facts.subscriptions.active_site {
            Some((owner, Some(Point::Expression(expr)))) if owner == caller => Some(expr),
            _ => None,
        }
    }

    pub(super) fn plan_runtime_call(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<(Option<ExprIdx>, InstanceId)> {
        let site = self.generated_site(caller);
        let target = self.runtime_instance(function, Some(caller))?;
        let reason = self.callee_throws(caller, target);
        self.raise_type(reason);
        self.generated_calls[caller].insert((site, function), target);
        Ok((site, target))
    }

    pub(super) fn require_shared(&mut self, function: Runtime) -> Result<()> {
        if !self.shared_calls.contains_key(&function) {
            let target = self.runtime_instance(function, None)?;
            self.shared_calls.insert(function, target);
        }
        Ok(())
    }

    pub(super) fn runtime_instance(
        &mut self,
        function: Runtime,
        caller: Option<InstanceId>,
    ) -> Result<InstanceId> {
        let template = self.index.runtime_template(function.name())?;
        let mut args = self.declared_arguments(template)?;
        for ty in &mut args {
            if *ty == Ty::OPEN {
                *ty = Ty::DYNAMIC;
            }
        }
        self.request_instance(InstanceReq::new(template, &args, caller))
    }

    pub(super) fn plan_copy(&mut self, caller: InstanceId, excludes: bool) -> Result<()> {
        if excludes
            || self
                .facts
                .query(caller, Flag::Source(DynamicSource::BoxedCall))
        {
            self.plan_runtime_call(caller, Runtime::CopyProperties)?;
        }
        Ok(())
    }

    pub(super) fn reflective_call(
        &mut self,
        caller: InstanceId,
        function: Runtime,
        operands: Option<&[(&Expr, Ty)]>,
    ) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        let date = function.needs_date_conversion();
        let hooks = match (function, operands) {
            (
                Runtime::HasProperty | Runtime::GetOwnPropertyDescriptor,
                Some([_, (index, key), ..]),
            ) => {
                if self.may_be_object(*key) {
                    self.make_dynamic(*key);
                }
                self.operand_may_call(caller, index, *key, true)
            }
            (_, Some(operands)) => operands
                .iter()
                .any(|&(expr, ty)| self.operand_may_call(caller, expr, ty, date)),
            (_, None) => self.reflective_sources(caller, date),
        };
        if !hooks {
            return Ok(());
        }
        let operands = operands.unwrap_or_default();
        if matches!(
            function,
            Runtime::DefineProperty | Runtime::DefineProperties | Runtime::Create
        ) {
            self.plan_runtime_call(caller, function)?;
            if let (Runtime::DefineProperty, [_, key, ..]) = (function, operands) {
                self.reflective_call(
                    caller,
                    Runtime::ToPrimitive,
                    Some(std::slice::from_ref(key)),
                )?;
            }
            return Ok(());
        }
        let operands = match (function, operands) {
            (Runtime::ToPrimitive, [value, ..]) => std::slice::from_ref(value),
            (_, args) => args,
        };
        let args = operands
            .iter()
            .map(|(expr, _)| Value::dynamic(self.operand(expr).origin))
            .collect::<Vec<_>>();
        self.record_runtime_call(caller, function, &args)
    }

    pub(super) fn iterator_overridden(&mut self, caller: InstanceId, source: Ty) -> bool {
        self.types.alternatives(&source).iter().any(|&ty| {
            let Some(kind) = builtins::typed_array(self.ctx, self.decls, self.types.kind(ty))
            else {
                return false;
            };
            let write = if let Some(properties) = self.types.view_properties(ty) {
                if self.facts.read_storage(caller, properties).1 != Ty::NEVER {
                    return true;
                }
                DynamicSource::UnknownIteratorWrite(kind)
            } else {
                DynamicSource::IteratorWrite(kind)
            };
            [
                write,
                DynamicSource::UnknownIteratorWrite(perry_mir::ValueKind::Json),
            ]
            .into_iter()
            .any(|write| self.facts.query(caller, Flag::Source(write)))
        })
    }

    /// Infer the yielded element and register the guest protocol where iteration can call it.
    pub(super) fn iterated_element_of(
        &mut self,
        caller: InstanceId,
        source: Ty,
        operand: &Expr,
    ) -> Result<Option<Ty>> {
        if matches!(source, Ty::BOTTOM | Ty::NEVER) {
            return Ok(Some(source));
        }
        let element = builtins::iterated_element(self.ctx, self.decls, self.types, source);
        let mut overridden = self.iterator_overridden(caller, source);
        if let TyKind::Union(arms) = self.types.kind(source) {
            for id in self.types.items(arms) {
                if let Some(view) = self.types.kind(self.types[id]).iterator_view(self.ctx) {
                    self.read_home(caller, view.home());
                    overridden = true;
                }
            }
        }
        let generator = matches!(
            builtins::generator(self.ctx, self.decls, self.types, source),
            Some((builtins::GeneratorKind::Sync, _))
        );
        if overridden
            || generator
            || matches!(source, Ty::DYNAMIC | Ty::OPEN)
                && (self
                    .facts
                    .query(caller, Flag::Source(DynamicSource::CallableProperty))
                    || self
                        .facts
                        .query(caller, Flag::Source(DynamicSource::IteratorProtocol)))
        {
            for function in [
                Runtime::OpenIterator,
                Runtime::StepIterator,
                Runtime::IteratorValue,
                Runtime::CloseIterator,
            ] {
                // The next operation receives the state returned by the opener.
                self.plan_runtime_call(caller, function)?;
            }
        }
        if overridden {
            self.record_conversion(
                caller,
                operand,
                ValueCoercion::Widen {
                    from: source,
                    to: Ty::DYNAMIC,
                },
            );
        }
        if !overridden && source != Ty::DYNAMIC {
            return Ok(element);
        }
        // Boxing the iterator protocol preserves the declared element contract.
        Ok(Some(
            self.declared_element(caller, operand)
                .unwrap_or(Ty::DYNAMIC),
        ))
    }

    fn declared_element(&mut self, caller: InstanceId, source: &Expr) -> Option<Ty> {
        let input = match source {
            Expr::Call { callee, .. } => callee.as_ref(),
            _ => source,
        };
        let Expr::LocalGet(id) = input else {
            return None;
        };
        let local = self.index.locals.row(*id)?;
        if !local.flags.contains(LocalFlags::PARAM_ANNOTATED) {
            return None;
        }
        let declared =
            self.index
                .substitute(self.types, local.declared, &self.type_bindings[caller]);
        let iterable = match source {
            Expr::Call { .. } => match self.types.kind(declared) {
                TyKind::Signature { result, .. } => result,
                _ => return None,
            },
            _ => declared,
        };
        builtins::iterated_element(self.ctx, self.decls, self.types, iterable)
            .filter(|&element| !self.types.may_reference(element))
    }

    fn reflective_sources(&mut self, caller: InstanceId, date: bool) -> bool {
        self.facts
            .query(caller, Flag::Source(DynamicSource::CallableProperty))
            || date
                && self
                    .facts
                    .query(caller, Flag::Source(DynamicSource::DateValue))
    }

    pub(super) fn may_be_object(&self, ty: Ty) -> bool {
        ty != Ty::BOTTOM && self.types.may_reference(ty)
    }

    /// Whether a reflective read of `expr` or one of its members can reach guest code.
    /// An object literal has only the property values evaluated here. Other references can
    /// already have accessors installed through an alias.
    pub(super) fn operand_may_call(
        &mut self,
        caller: InstanceId,
        expr: &Expr,
        ty: Ty,
        date: bool,
    ) -> bool {
        if !self.may_be_object(ty) {
            return false;
        }
        if let TyKind::Object { props, index: None } = self.types.kind(ty)
            && let Some(mut fields) = self.index.expressions.object_fields(expr)
        {
            return fields.any(|(name, value)| {
                self.types
                    .object_slice(props)
                    .iter()
                    .find(|p| self.types.name_str(p.name) == name)
                    .map(|p| p.ty)
                    .is_none_or(|ty| self.operand_may_call(caller, value, ty, date))
            });
        }
        self.reflective_sources(caller, date)
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, analyzed
    /// as the built-in call it implements: its JSON operands are dynamic, its reflective reads
    /// observed, and the `runtime.ts` function that runs it where guest hooks are reachable is
    /// demanded.
    pub(super) fn eval_bridged_intrinsic(
        &mut self,
        s: &mut EvalState,
        op: perry_mir::Intrinsic,
        args: &'h [Expr],
        arg_tys: &[Ty],
    ) -> Result<Ty> {
        let mut operands = Vec::new();
        for (index, (arg, &ty)) in args.iter().zip(arg_tys).enumerate() {
            if op.takes_json(index) {
                if matches!(
                    op,
                    perry_mir::Intrinsic::JsonKeys | perry_mir::Intrinsic::JsonNames
                ) {
                    self.reach_homes(ty);
                    self.box_own_methods(ty);
                } else {
                    self.record_coercion(s.inst, arg, ty, Ty::DYNAMIC);
                }
                operands.push((arg, ty));
            }
        }
        self.observe_reflectively(s.inst, op, Some(&operands))?;
        if self.instances[s.inst].invocation == Invocation::Builtin
            && self.decls.world.missing_service(op).is_some()
        {
            return Ok(Ty::NEVER);
        }
        Ok(builtins::intrinsic_result(self.ctx, self.types, op))
    }

    /// Records that code in `reader` converts a value of type `ty` with ToPrimitive, which calls
    /// an object's conversion methods: they become reachable from dynamic code, and `reader`
    /// calls `toPrimitive` of `runtime.ts` once guest hooks are reachable.
    pub(super) fn convert_to_primitive(&mut self, reader: InstanceId, ty: Ty) -> Result<()> {
        if !self.may_be_object(ty) {
            return Ok(());
        }
        self.make_dynamic(ty);
        self.reflective_call(reader, Runtime::ToPrimitive, None)
    }

    pub(super) fn eval_operator<const N: usize>(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        mut operands: [Ty; N],
        hint: &str,
        apply: impl FnOnce(&mut Self, [Ty; N]) -> Ty,
    ) -> Result<Ty> {
        let mut conversions = [None; 2];
        for (operand, conversion) in operands.iter_mut().zip(&mut conversions) {
            if let Some(domain) = self.types.integer_domain(self.ctx, self.decls, *operand) {
                *operand = Ty::integer_value(domain);
            } else if let Some(target) = self.primitive_member(reader, *operand, hint)? {
                *operand = self
                    .facts
                    .read_storage(reader, self.instances[target].return_loc)
                    .1;
                *conversion = Some(target);
            } else {
                self.convert_to_primitive(reader, *operand)?;
            }
            if *operand == Ty::NEVER {
                break;
            }
        }
        let result = if operands.contains(&Ty::NEVER) {
            Ty::NEVER
        } else {
            apply(self, operands)
        };
        if conversions.iter().any(Option::is_some)
            || matches!(expr, Expr::Binary { .. }) && !matches!(result, Ty::NUMBER | Ty::BOTTOM)
        {
            self.record_site(
                reader,
                expr,
                SiteResolution::Primitive {
                    conversions,
                    result: self.types.widened(result),
                },
            );
        } else {
            self.clear_site(reader, expr);
        }
        Ok(result)
    }

    /// The instance that converts a built-in object of type `ty` with ToPrimitive and `hint`:
    /// the `valueOf` of its prototype where it has one and the hint is not "string", else its
    /// `toString`, which frozen intrinsics keep. `Date.prototype[Symbol.toPrimitive]` takes
    /// `toString` for the default hint too; Temporal's `valueOf` throws. An error keeps its
    /// native display.
    pub(super) fn primitive_member(
        &mut self,
        reader: InstanceId,
        ty: Ty,
        hint: &str,
    ) -> Result<Option<InstanceId>> {
        if !self.may_be_object(ty) || self.native_error(ty) {
            return Ok(None);
        }
        let date = self.types.instance_test(self.ctx, ty, "Date") == Some(true);
        let keys: &[&str] = match hint {
            "number" => &["valueOf", "toString"],
            "default" if !date => &["valueOf", "toString"],
            _ => &["toString"],
        };
        for &key in keys {
            if let Some(template) = self.member_function(ty, BuiltinKey::Name(key))? {
                let receiver = Receiver::Object(self.types.widened(ty));
                let request =
                    InstanceReq::new(template, &[], Some(reader)).receiver(Some(receiver));
                return self.request_instance(request).map(Some);
            }
        }
        Ok(None)
    }

    /// Demand `ToPrimitive` when a `Response` / `Response.json` init options bag has a dynamic
    /// or object `status` field.
    pub(super) fn demand_response_init_hooks(
        &mut self,
        caller: InstanceId,
        init_ty: Ty,
    ) -> Result<()> {
        let stripped = self.types.strip_nullish(init_ty).0;
        if matches!(stripped, Ty::BOTTOM | Ty::NEVER) {
            return Ok(());
        }
        let needs_hook = self.object_props_of(stripped).is_none_or(|props| {
            props
                .iter()
                .find(|p| self.types.name_str(p.name) == "status")
                .is_some_and(|p| self.may_be_object(p.ty))
        });
        if needs_hook {
            self.reflective_call(caller, Runtime::ToPrimitive, None)?;
        }
        Ok(())
    }

    /// Records that the program stores a value of type `value` in a property, a descriptor or a
    /// prototype, where a getter, a `toJSON` or a conversion method is looked up.
    pub(super) fn place(&mut self, value: Ty) -> Result<()> {
        if self.places_dynamic || !self.types.alternatives(&value).contains(&Ty::DYNAMIC) {
            return Ok(());
        }
        self.places_dynamic = true;
        if !self.boxed.is_empty() {
            self.facts
                .observe_dynamic_source(DynamicSource::CallableProperty);
        }
        Ok(())
    }
}
