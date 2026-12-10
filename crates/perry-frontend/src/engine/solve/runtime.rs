//! Functions of the runtime module, `runtime.ts`. Generated code calls them where a dynamic
//! value can reach guest code: a getter, a `toJSON` method or a conversion method. The Rust
//! runtime cannot make such calls, since the collector runs only at guest safe points.
use super::*;

/// Declares [Runtime], each function by its name in `runtime.ts`.
macro_rules! runtime_functions {
    ($($(#[doc = $doc:literal])* $function:ident = $name:literal,)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
        pub(crate) enum Runtime {
            $($(#[doc = $doc])* $function,)*
        }

        impl Runtime {
            fn name(self) -> &'static str {
                match self {
                    $(Self::$function => $name,)*
                }
            }
        }
    };
}

runtime_functions! {
    /// `toPrimitive(value, hint)`, ToPrimitive with hint `"default"`, `"number"` or `"string"`.
    ToPrimitive = "toPrimitive",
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
    /// `argumentList(target, list)`, the callable check and CreateListFromArrayLike of
    /// `Function.prototype.apply`.
    ArgumentList = "argumentList",
    /// `openIterator(source, arrayLike)`, open a dynamic iterable or array-like.
    OpenIterator = "openIterator",
    /// `stepIterator(state, position)`, advance a dynamic iterator opened by `openIterator`.
    StepIterator = "stepIterator",
    /// `iteratorValue(state)`, read the current element from a dynamic iterator state.
    IteratorValue = "iteratorValue",
    /// `closeIterator(state, abrupt)`, close a dynamic iterator on early loop exit.
    CloseIterator = "closeIterator",
    /// `toStringTag(value)`, accessor-aware `Symbol.toStringTag` read for
    /// `Object.prototype.toString`.
    ToStringTag = "toStringTag",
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
}

impl Runtime {
    pub(super) const fn has_hook_parameter(self) -> bool {
        matches!(
            self,
            Self::ToPrimitive
                | Self::Join
                | Self::DefineProperty
                | Self::DefineProperties
                | Self::Create
                | Self::ErrorToString
        )
    }

    pub(crate) const fn implements(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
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
            JsonObjectToString => Some(Self::ToStringTag),
            _ => Self::implements(op),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct GeneratedCall {
    pub(crate) target: InstanceId,
    /// The last argument of helpers that specialize their guest method lookups.
    pub(crate) hooks: Option<bool>,
}

/// Calls generated for a source expression or directly in a synthesized body.
pub(crate) type GeneratedCalls =
    std::collections::BTreeMap<(Option<crate::engine::types::ExprIdx>, Runtime), GeneratedCall>;

impl<'h> Solver<'h, '_> {
    /// Whether `caller` runs with native operations in place of runtime calls: a function of the
    /// runtime module other than a built-in member, which runs as source code does.
    pub(super) fn runs_natively(&self, caller: InstanceId) -> bool {
        let instance = &self.instances[caller];
        self.index.in_runtime(instance.template) && instance.invocation != Invocation::Builtin
    }

    pub(super) fn demand_runtime(&mut self, caller: InstanceId, function: Runtime) -> Result<()> {
        self.record_runtime_call(caller, function, &[], None)
    }

    pub(super) fn record_runtime_call(
        &mut self,
        caller: InstanceId,
        function: Runtime,
        operands: &[Ty],
        hooks: Option<bool>,
    ) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        let site = self
            .active_site
            .filter(|&(owner, _)| owner == caller)
            .map(|(_, site)| site);
        let target = self.runtime_instance(function, Some(caller), operands, hooks)?;
        self.generated_calls[caller].insert((site, function), GeneratedCall { target, hooks });
        Ok(())
    }

    pub(super) fn request_init_runtime(&mut self, function: Runtime) -> Result<()> {
        if !self.init_calls.contains_key(&function) {
            let target = self.runtime_instance(function, None, &[], None)?;
            self.init_calls.insert(function, target);
        }
        Ok(())
    }

    fn runtime_instance(
        &mut self,
        function: Runtime,
        caller: Option<InstanceId>,
        operands: &[Ty],
        hooks: Option<bool>,
    ) -> Result<InstanceId> {
        let template = self.runtime_template(function.name())?;
        let mut args = self.declared_arguments(template)?;
        for ty in &mut args {
            if *ty == Ty::OPEN {
                *ty = Ty::DYNAMIC;
            }
        }
        for (parameter, &operand) in args.iter_mut().zip(operands) {
            *parameter = self.reflective_argument(operand, hooks.unwrap_or(false));
        }
        if let Some(hooks) = hooks {
            let flag = args
                .last_mut()
                .ok_or_else(|| Diagnostic::internal("guest operation without a hook parameter"))?;
            *flag = self.types.boolean_literal(hooks);
        }
        self.request_instance(InstanceReq::new(template, &args, caller))
    }

    /// The template of the `runtime.ts` function `name`.
    pub(super) fn runtime_template(&self, name: &str) -> Result<TemplateId> {
        let binding = crate::modules::runtime_function(name);
        (self.index.views.iter_enumerated())
            .find(|(_, view)| view.kind == TemplateKind::Function && view.name == binding)
            .map(|(id, _)| id)
            .ok_or_else(|| Diagnostic::internal(format!("runtime.ts has no {name}")))
    }

    /// Demand `function` for `caller` once guest hooks are reachable.
    pub(super) fn demand_guest_runtime(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        self.subscriptions.read(caller, Fact::GuestHooks);
        let hooks = self.facts.guest_hooks;
        if function.has_hook_parameter() {
            self.record_runtime_call(caller, function, &[], Some(hooks))?;
        } else if hooks {
            self.demand_runtime(caller, function)?;
        }
        Ok(())
    }

    /// Demand the dynamic iterator helpers for `caller` once guest hooks are reachable.
    pub(super) fn demand_iter_runtime(&mut self, caller: InstanceId) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        self.subscriptions.read(caller, Fact::GuestHooks);
        if self.facts.guest_hooks {
            for func in [
                Runtime::OpenIterator,
                Runtime::StepIterator,
                Runtime::IteratorValue,
                Runtime::CloseIterator,
            ] {
                self.demand_runtime(caller, func)?;
            }
        }
        Ok(())
    }

    /// Mark that dynamic values can reach guest code (a boxed guest function, or a boxed built-in
    /// once dynamic values are placed in properties/descriptors/prototypes).
    pub(super) fn mark_guest_hooks(&mut self) {
        if !self.facts.guest_hooks {
            self.facts.guest_hooks = true;
            self.facts.mark(Fact::GuestHooks);
        }
    }

    /// Mark that an array element may have been deleted or written sparsely.
    pub(super) fn mark_sparse_writes(&mut self) {
        if !self.sparse_writes {
            self.sparse_writes = true;
            self.facts.mark(Fact::SparseWrites);
        }
    }

    /// Whether a value of type `ty` may be an object or dynamic value whose primitive conversion
    /// can invoke a guest `valueOf`, `toString`, or `Symbol.toPrimitive` hook.
    pub(super) fn may_invoke_to_primitive(&self, ty: Ty) -> bool {
        self.types.alternatives(&ty).iter().any(|&a| {
            !matches!(
                self.types.kind(a),
                TyKind::Number
                    | TyKind::NumberLiteral(_)
                    | TyKind::Int32
                    | TyKind::Integer(_)
                    | TyKind::String
                    | TyKind::Literal(_)
                    | TyKind::Boolean
                    | TyKind::BooleanLiteral(_)
                    | TyKind::BigInt
                    | TyKind::Symbol
                    | TyKind::Null
                    | TyKind::Void
                    | TyKind::Never
                    | TyKind::Bottom
            )
        })
    }

    /// Guest accessors observe the dynamic view. A union also uses that view to preserve
    /// its active alternative when the intrinsic consumes it.
    pub(super) fn reflective_argument(&self, ty: Ty, hooks: bool) -> Ty {
        if hooks || matches!(self.types.kind(ty), TyKind::Union(_)) {
            Ty::DYNAMIC
        } else {
            ty
        }
    }

    /// Whether a reflective read of `expr` or one of its members can reach guest code.
    /// An object literal has only the property values evaluated here. Other references can
    /// already have accessors installed through an alias.
    pub(super) fn operand_may_call(&mut self, caller: InstanceId, expr: &Expr, ty: Ty) -> bool {
        if !self.may_invoke_to_primitive(ty) {
            return false;
        }
        if let TyKind::Object { props, index: None } = self.types.kind(ty)
            && let Some(mut fields) =
                hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            return fields.any(|(name, value)| {
                self.types
                    .object_slice(props)
                    .iter()
                    .find(|p| self.types.name_str(p.name) == name)
                    .map(|p| p.ty)
                    .is_none_or(|ty| self.operand_may_call(caller, value, ty))
            });
        }
        self.subscriptions.read(caller, Fact::GuestHooks);
        self.facts.guest_hooks
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, analyzed
    /// as the built-in call it implements: its JSON operands are dynamic, its reflective reads
    /// observed, and the `runtime.ts` function that runs it where guest hooks are reachable is
    /// demanded.
    pub(super) fn eval_bridged_intrinsic(
        &mut self,
        s: &mut EvalState<'h>,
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
        Ok(builtins::intrinsic_result(self.ctx, self.types, op))
    }

    /// Records that code in `reader` converts a value of type `ty` with ToPrimitive, which calls
    /// an object's conversion methods: they become reachable from dynamic code, and `reader`
    /// calls `toPrimitive` of `runtime.ts` once guest hooks are reachable.
    pub(super) fn convert_to_primitive(&mut self, reader: InstanceId, ty: Ty) -> Result<()> {
        if !self.may_invoke_to_primitive(ty) {
            return Ok(());
        }
        self.make_dynamic(ty);
        self.demand_guest_runtime(reader, Runtime::ToPrimitive)
    }

    /// Request the conversion of a specific operand, whose fresh properties are known before
    /// aliases can install conversion methods.
    pub(super) fn primitive_operand_runtime(
        &mut self,
        caller: InstanceId,
        expr: &Expr,
        ty: Ty,
    ) -> Result<()> {
        let hooks = self.operand_may_call(caller, expr, ty);
        self.record_runtime_call(caller, Runtime::ToPrimitive, &[ty], Some(hooks))
    }

    /// ToPrimitive of `operands`, the operand types of the operator `expr`, with `hint`
    /// ("default" or "number"): their types after it. The site records the conversion of each
    /// built-in object for lowering, and another operand converts as
    /// [Self::convert_to_primitive] records.
    pub(super) fn convert_operands<const N: usize>(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        mut operands: [Ty; N],
        hint: &str,
    ) -> Result<[Ty; N]> {
        let mut conversions = [None; 2];
        for (operand, conversion) in operands.iter_mut().zip(&mut conversions) {
            if let Some(target) = self.primitive_member(reader, *operand, hint)? {
                *operand = self.read_loc(self.instances[target].return_loc, reader);
                *conversion = Some(target);
            } else {
                self.convert_to_primitive(reader, *operand)?;
            }
        }
        if conversions.iter().any(Option::is_some) {
            self.record_site(reader, expr, SiteResolution::Primitive(conversions));
        } else {
            self.clear_site(reader, expr);
        }
        Ok(operands)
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
        if !self.may_invoke_to_primitive(ty) || self.native_error(ty) {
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

    /// Whether built-in `method` can coerce its arguments through `number_operand`, `number_or`,
    /// `display`, or `property_key`.
    pub(super) fn method_coerces_arguments(method: crate::methods::Method) -> bool {
        use crate::methods::Method::*;
        !matches!(
            method,
            WeakHas
                | WeakDelete
                | WeakGet
                | WeakSet
                | WeakAdd
                | ArrayPush
        )
    }

    /// Demand `ToPrimitive` when a `Response` / `Response.json` init options bag has a dynamic
    /// or object `status` field.
    pub(super) fn demand_response_init_hooks(
        &mut self,
        caller: InstanceId,
        init_ty: Ty,
    ) -> Result<()> {
        let stripped = self.types.strip_nullish(init_ty).0;
        if stripped == Ty::BOTTOM || stripped == Ty::VOID || stripped == Ty::NULL {
            return Ok(());
        }
        let needs_hook = self.object_props_of(stripped).is_none_or(|props| {
            props
                .iter()
                .find(|p| self.types.name_str(p.name) == "status")
                .is_some_and(|p| self.may_invoke_to_primitive(p.ty))
        });
        if needs_hook {
            self.demand_guest_runtime(caller, Runtime::ToPrimitive)?;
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
            self.mark_guest_hooks();
        }
        Ok(())
    }
}
