//! Functions of the runtime module, `runtime.ts`. Generated code calls them where a dynamic
//! value can reach guest code: a getter, a `toJSON` method or a conversion method. The Rust
//! runtime cannot make such calls, since the collector runs only at guest safe points.
use super::*;

pub(super) enum Iteration {
    Native(Option<Ty>),
    Protocol(Ty),
}

impl Iteration {
    pub(super) fn element(self) -> Option<Ty> {
        match self {
            Self::Native(element) => element,
            Self::Protocol(element) => Some(element),
        }
    }
}

impl Runtime {
    fn uses_primitive_conversion(self) -> bool {
        matches!(
            self,
            Self::ToPrimitive
                | Self::Join
                | Self::DefineProperty
                | Self::ReflectDefineProperty
                | Self::DefineProperties
                | Self::ErrorToString
        )
    }

    pub(crate) const fn implementation(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonHasProperty => Some(Self::HasProperty),
            JsonDescriptor => Some(Self::GetOwnPropertyDescriptor),
            JsonDefineProperty => Some(Self::DefineProperty),
            JsonReflectDefineProperty => Some(Self::ReflectDefineProperty),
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

use super::protocol::{CallSite, Sites, at};
use crate::engine::types::ExprIdx;
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct GeneratedCalls {
    pub(super) by_body: IdxVec<InstanceId, Sites<InstanceId>>,
    pub(super) iterations: Sites<IteratorTargets>,
    pub(in crate::engine) shared: BTreeMap<Runtime, InstanceId>,
}

impl GeneratedCalls {
    pub(super) fn register_body(&mut self) {
        self.by_body.push(BTreeMap::new());
    }

    pub(crate) fn iteration(
        &self,
        caller: InstanceId,
        site: Option<ExprIdx>,
    ) -> Option<IteratorTargets> {
        at(&self.iterations, site, caller.raw())
    }

    pub(crate) fn target(
        &self,
        caller: Option<InstanceId>,
        site: Option<ExprIdx>,
        function: Runtime,
    ) -> Option<InstanceId> {
        if let Some(&target) = self.shared.get(&function) {
            return Some(target);
        }
        at(&self.by_body[caller?], site, function as u32)
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn plan_runtime_call(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<(CallSite, InstanceId)> {
        let site = self.generated_site(caller);
        let target = self.resolve_runtime(caller, function)?;
        self.generated_calls.by_body[caller]
            .insert((super::protocol::position(site.1), function as u32), target);
        Ok((site, target))
    }

    /// Whether `caller` runs with native operations in place of runtime calls: a function of the
    /// runtime module other than a built-in member, which runs as source code does.
    pub(super) fn runs_natively(&self, caller: InstanceId) -> bool {
        let instance = &self.instances[caller];
        instance
            .invocation
            .runs_natively(self.index.in_runtime(instance.template))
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
        self.apply_generated(site, function, target, operands);
        Ok(())
    }

    pub(super) fn plan_property_calls(&mut self) -> Result<()> {
        let boxed = self.facts.flags.observes(DynamicSource::BoxedCall);
        if boxed && self.facts.flags.reads_prototype {
            self.require_shared(Runtime::InstallObjectAccessors)?;
        }
        if boxed {
            self.require_shared(Runtime::OrdinaryGet)?;
        }
        let flags = &self.facts.flags;
        let dynamic_view = flags.assigns_object_to_dynamic
            && flags
                .homes
                .intersects(Homes::of(&[Home::TypedArrayPrototype]));
        if flags.coerces_indexed_property || dynamic_view {
            let target = self.runtime_instance(Runtime::AssignIndexedProperty, None)?;
            self.generated_calls
                .shared
                .insert(Runtime::AssignProperty, target);
        } else if boxed {
            self.require_shared(Runtime::AssignProperty)?;
        }
        if self.facts.flags.shows_descriptors && self.facts.flags.reads_prototype {
            // A descriptor of a built-in prototype's configurable data property shows the getter
            // and setter that `runtime.ts` makes before the built-ins are frozen.
            self.require_shared(Runtime::Overrides)?;
        }
        Ok(())
    }

    pub(super) fn require_shared(&mut self, function: Runtime) -> Result<()> {
        if !self.generated_calls.shared.contains_key(&function) {
            let target = self.runtime_instance(function, None)?;
            self.generated_calls.shared.insert(function, target);
        }
        Ok(())
    }

    pub(super) fn plan_copy(&mut self, caller: InstanceId, excludes: bool) -> Result<()> {
        if excludes || self.facts.has_source(caller, DynamicSource::BoxedCall) {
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
        let converts = function.uses_primitive_conversion();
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
                .any(|&(expr, ty)| self.operand_may_call(caller, expr, ty, converts)),
            (_, None) => self.reflective_sources(caller, converts),
        };
        if !hooks {
            return Ok(());
        }
        let operands = operands.unwrap_or_default();
        if matches!(
            function,
            Runtime::DefineProperty
                | Runtime::ReflectDefineProperty
                | Runtime::DefineProperties
                | Runtime::Create
        ) {
            self.plan_runtime_call(caller, function)?;
            if let (Runtime::DefineProperty | Runtime::ReflectDefineProperty, [_, key, ..]) =
                (function, operands)
            {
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

    pub(super) fn native_sequence(&self, ty: Ty) -> bool {
        let kind = self.types.kind(ty);
        kind.is_array()
            || matches!(kind, TyKind::Tuple(_))
            || builtins::typed_array(self.ctx, self.decls, kind).is_some()
    }

    pub(super) fn iterator_overridden(
        &mut self,
        caller: InstanceId,
        source: Ty,
        operand: &Expr,
    ) -> bool {
        let sequence = self
            .types
            .alternatives(&source)
            .iter()
            .any(|&ty| self.native_sequence(ty));
        let replaceable = sequence
            || self.may_be_object(source)
                && builtins::iterated_element(self.ctx, self.decls, self.types, source).is_none();
        replaceable
            && self.has_property(
                caller,
                self.operand(operand).origin,
                origins::Probe::Method(self.iterator_key),
            )
    }

    /// Infer the yielded element and register the guest protocol where iteration can call it.
    pub(super) fn iteration_of(
        &mut self,
        caller: InstanceId,
        source: Ty,
        operand: &Expr,
    ) -> Result<Iteration> {
        if source == Ty::BOTTOM {
            return Ok(Iteration::Native(Some(source)));
        }
        if source.is_nullish_or_never() {
            return Ok(Iteration::Native(Some(Ty::NEVER)));
        }
        let element = builtins::iterated_element(self.ctx, self.decls, self.types, source);
        let mut overridden = self.iterator_overridden(caller, source, operand);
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
                    .has_source(caller, DynamicSource::CallableProperty)
                    || self
                        .facts
                        .has_source(caller, DynamicSource::DynamicIterable)
                    || self.facts.modified_at(
                        self.types,
                        caller,
                        Change::Protocol,
                        self.iterator_key,
                    ))
        {
            self.plan_iteration(caller)?;
        }
        if overridden {
            self.reach_homes(source);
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
            return Ok(Iteration::Native(element));
        }
        let declared = self.declared_element(caller, operand);
        let element = declared.unwrap_or(Ty::DYNAMIC);
        Ok(Iteration::Protocol(element.yielded(declared.is_some())))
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
            .filter(|&element| !self.types.contains_func(element))
    }

    fn reflective_sources(&mut self, caller: InstanceId, converts: bool) -> bool {
        self.facts
            .has_source(caller, DynamicSource::CallableProperty)
            || converts
                && (self
                    .facts
                    .has_source(caller, DynamicSource::PrototypeConversion)
                    || self.conversion_changed(caller))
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
        converts: bool,
    ) -> bool {
        if !self.may_be_object(ty) {
            return false;
        }
        if let TyKind::Object { props, index: None } = self.types.kind(ty)
            && let Some(mut fields) = self.index.expressions.object_fields(expr)
        {
            return fields.any(|(name, value)| {
                self.types
                    .named_field(props, 0, name)
                    .map(|(_, p)| p.ty)
                    .is_none_or(|ty| self.operand_may_call(caller, value, ty, converts))
            });
        }
        self.reflective_sources(caller, converts)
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
        match op {
            perry_mir::Intrinsic::FinalizationRegister => {
                self.require_shared(Runtime::RunFinalizers)?;
            }
            perry_mir::Intrinsic::JsonReceiverLabel => self.facts.flags.labels_receivers = true,
            _ => {}
        }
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

    pub(super) fn conversion_may_change(&mut self, reader: InstanceId, ty: Ty) -> bool {
        // Temporal values have no dynamic form on which to install a conversion hook.
        let temporal = builtins::native_kind(self.ctx, self.decls, self.types.kind(ty))
            .is_some_and(perry_mir::ValueKind::is_temporal);
        !temporal && self.conversion_changed(reader)
    }

    fn conversion_changed(&mut self, reader: InstanceId) -> bool {
        let primitive =
            origins::Property::symbol(self.types, &Expr::WellKnownSymbol("toPrimitive"));
        self.facts
            .modified_at(self.types, reader, Change::Protocol, primitive)
            || events::CONVERSION_KEYS
                .into_iter()
                .any(|key| self.protocol_write(reader, key))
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
        if !self.may_be_object(ty)
            || self.native_error(ty)
            || self.conversion_may_change(reader, ty)
        {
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
            self.facts.add_source(DynamicSource::CallableProperty);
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
}
