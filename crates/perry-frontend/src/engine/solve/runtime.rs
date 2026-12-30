//! Functions of the runtime module, `runtime.ts`. Generated code calls them where a dynamic
//! value can reach guest code: a getter, a `toJSON` method or a conversion method. The Rust
//! runtime cannot make such calls, since the collector runs only at guest safe points.
use super::*;

pub(super) enum Iteration {
    Native(Option<Ty>),
    Protocol,
}

impl Iteration {
    pub(super) fn element(self) -> Option<Ty> {
        match self {
            Self::Native(element) => element,
            Self::Protocol => Some(Ty::DYNAMIC),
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

use super::heap::Inputs;
use super::protocol::{Sites, at};
use crate::engine::types::{ChildPairs, ExprIdx};
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct GeneratedCalls {
    pub(super) by_body: IdxVec<InstanceId, Sites<InstanceId>>,
    pub(super) iterations: Sites<IteratorTargets>,
    pub(in crate::engine) shared: BTreeMap<Runtime, InstanceId>,
    /// The fields that a host type asks for and that only an edit gave to an object.
    pub(crate) gained: std::collections::BTreeSet<String>,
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
        operands: &[(&Expr, Ty)],
    ) -> Result<()> {
        let site = self.generated_site(caller);
        let target = self.resolve_runtime(caller, function, &Inputs::plain(operands))?;
        self.generated_calls.by_body[caller]
            .insert((super::protocol::position(site), function as u32), target);
        Ok(())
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
        operands: &[(&Expr, Ty)],
    ) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        self.plan_runtime_call(caller, function, operands)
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

    /// The decoder of a value that leaves the component runs no accessors, so it reads a copy.
    pub(super) fn plan_decoded(&mut self, reader: InstanceId, ty: Ty) -> Result<()> {
        let mut parts = Vec::new();
        self.types.holds(ty, &mut |_, part| {
            parts.push(part);
            false
        });
        let accessor = Probe::Accessor(Property::Any);
        if (parts.into_iter()).any(|part| self.changed(reader, part, accessor)) {
            self.require_shared(Runtime::EvaluatedData)?;
        }
        Ok(())
    }

    /// Finds the fields of `host` that a value has outside its layout.
    pub(super) fn plan_gained(&mut self, reader: InstanceId, ty: Ty, host: Ty) {
        let mut pending = vec![(ty, host)];
        let mut seen = std::collections::HashSet::new();
        while let Some((ty, host)) = pending.pop() {
            if !seen.insert((ty, host)) {
                continue;
            }
            for arm in self.types.alternatives(ty).to_vec() {
                for choice in self.types.alternatives(host).to_vec() {
                    let (Some(own), Some(wanted)) =
                        (self.types.layout(arm), self.types.layout(choice))
                    else {
                        continue;
                    };
                    if let (Layout::Record(own), Layout::Record(wanted)) = (own, wanted) {
                        for field in self.types.object_slice(wanted).to_vec() {
                            let shown = (self.types.object_slice(own).iter())
                                .any(|own| own.name == field.name);
                            let name = self.types.name_str(field.name).to_owned();
                            if !shown && self.gains_member(reader, arm, &name) {
                                self.generated_calls.gained.insert(name);
                            }
                        }
                    }
                    if let Some(mut pairs) = ChildPairs::new(own, wanted) {
                        while let Some(pair) = pairs.next_match(self.types) {
                            pending.push(pair);
                        }
                    }
                }
            }
        }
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
            self.plan_runtime_call(caller, Runtime::CopyProperties, &[])?;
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
            self.plan_runtime_call(caller, function, &[])?;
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
        self.record_runtime_call(caller, function, operands)
    }

    pub(super) fn native_sequence(&self, ty: Ty) -> bool {
        let kind = self.types.kind(ty);
        kind.is_array()
            || matches!(kind, TyKind::Layout(Layout::Tuple(_)))
            || kind.typed_array().is_some()
    }

    pub(super) fn iterator_overridden(&mut self, caller: InstanceId, source: Ty) -> bool {
        self.changed(caller, source, Probe::Member(self.iterator_key))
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
        if let Some(reason) = self.caught_reason(source) {
            self.observe_exception(reason);
            return self.iteration_of(caller, Ty::DYNAMIC, operand);
        }
        let view = self.types.kind(source).iterator_view();
        let sparse = matches!(view, Some(perry_mir::iteration::IteratorView::Array(_)))
            && self.facts.has_source(caller, DynamicSource::SparseArrays);
        let read = match self.types.layout(source) {
            Some(layout) if sparse => {
                let layout = (self.types).map_layout(layout, |types, item| {
                    types.with_absences(item, Absence::Undefined)
                });
                self.types.describe(layout)
            }
            _ => source,
        };
        let element = self.iterated_item(read);
        let mut overridden = self.iterator_overridden(caller, source);
        if let TyKind::Union(arms) = self.types.kind(source) {
            for id in self.types.items(arms) {
                if let Some(view) = self.types.kind(self.types[id]).iterator_view() {
                    self.read_home(caller, view.home());
                    overridden = true;
                }
            }
        }
        if overridden
            || (self.types.alternatives(source).iter())
                .any(|&arm| self.types.kind(arm).dynamic_view().is_some())
            || matches!(source, Ty::DYNAMIC | Ty::OPEN)
                && (self.reads_iterators(caller)
                    || self
                        .facts
                        .has_source(caller, DynamicSource::CallableProperty)
                    || self
                        .facts
                        .has_source(caller, DynamicSource::DynamicIterable)
                    || self.protocol_write(caller, self.iterator_key))
        {
            self.plan_iteration(caller)?;
        }
        if overridden {
            self.reach_homes(source);
            self.site_mut(caller, operand)?.protocol = true;
        }
        if !overridden && source != Ty::DYNAMIC {
            return Ok(Iteration::Native(element));
        }
        Ok(Iteration::Protocol)
    }

    /// Reads the protocol of the built-in iterators that dynamic code can hold, if any.
    fn reads_iterators(&mut self, caller: InstanceId) -> bool {
        let mut reads = false;
        for home in [
            Home::ArrayIteratorPrototype,
            Home::StringIteratorPrototype,
            Home::MapIteratorPrototype,
            Home::SetIteratorPrototype,
        ] {
            if self.facts.reaches(caller, Homes::of(&[home])) {
                self.read_home(caller, home);
                reads = true;
            }
        }
        reads
    }

    /// The type of the items that the native iteration of `source` yields.
    pub(super) fn iterated_item(&mut self, source: Ty) -> Option<Ty> {
        builtins::iterated_element(self.types, source)
    }

    pub(super) fn items_of(
        &mut self,
        caller: InstanceId,
        source: Ty,
        operand: &Expr,
    ) -> Result<Ty> {
        let element = self.iteration_of(caller, source, operand)?.element();
        Ok(self.element_read(caller, source, element.unwrap_or(Ty::DYNAMIC)))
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
        if let Some(Layout::Record(props)) = self.types.layout(ty)
            && let Some(mut fields) = self.index.expressions.object_fields(expr)
        {
            return fields.any(|(name, value)| {
                self.types
                    .named_field(props, 0, name)
                    .map(|(_, p)| p.ty)
                    .is_none_or(|ty| self.operand_may_call(caller, value, ty, converts))
            });
        }
        !self.is_plain(caller, ty) && self.reflective_sources(caller, converts)
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, analyzed
    /// as the built-in call it implements: its JSON operands are dynamic, its reflective reads
    /// observed, and the `runtime.ts` function that runs it where guest hooks are reachable is
    /// demanded.
    pub(super) fn eval_bridged_intrinsic(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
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
                    self.box_own_properties(ty);
                } else {
                    self.record_coercion(s.inst, ty, Ty::DYNAMIC);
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
        let result = builtins::signature_result(self.ctx, self.types, op.result_kinds());
        self.fresh_array(s.inst, expr, result)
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
            if let Some(domain) = self.types.integer_domain(*operand) {
                *operand = Ty::integer_value(domain);
            } else if let Some(target) = self.primitive_member(reader, *operand, hint)? {
                *operand = self.read_slot(reader, self.instances[target].return_loc);
                *conversion = Some(target);
            } else {
                self.convert_to_primitive(reader, *operand)?;
                if self.native_error(*operand) {
                    *operand = Ty::DYNAMIC;
                }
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
        !self.lacks_dynamic_form(ty)
            && (self.conversion_members().into_iter())
                .any(|key| self.changed(reader, ty, Probe::Member(key)))
    }

    fn conversion_changed(&mut self, reader: InstanceId) -> bool {
        self.conversion_members()
            .into_iter()
            .any(|key| self.protocol_write(reader, key))
    }

    fn conversion_members(&mut self) -> Vec<Property> {
        let primitive = Property::symbol(self.types, &Expr::WellKnownSymbol("toPrimitive"));
        let named = events::CONVERSION_KEYS.map(|key| Property::Field(self.types.intern_name(key)));
        named.into_iter().chain([primitive]).collect()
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
        let date = self.types.instance_test(ty, "Date") == Some(true);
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
        if self.places_dynamic || !self.types.alternatives(value).contains(&Ty::DYNAMIC) {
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
