//! Functions of the runtime module, `runtime.ts`. Generated code calls them where a dynamic
//! value can reach guest code: a getter, a `toJSON` method or a conversion method. The Rust
//! runtime cannot make such calls, since the collector runs only at guest safe points.
use super::*;

/// Declares [Runtime], each function with its name in `runtime.ts` and its parameter count.
macro_rules! runtime_functions {
    ($($(#[doc = $doc:literal])* $function:ident = $name:literal / $arity:literal,)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub(crate) enum Runtime {
            $($(#[doc = $doc])* $function,)*
        }

        impl Runtime {
            pub(super) const ALL: [Self; [$($name),*].len()] = [$(Self::$function),*];

            /// The function's name in `runtime.ts` and its parameter count.
            fn signature(self) -> (&'static str, usize) {
                match self {
                    $(Self::$function => ($name, $arity),)*
                }
            }
        }
    };
}

runtime_functions! {
    /// `toPrimitive(value, hint)`, ToPrimitive with hint `"default"`, `"number"` or `"string"`.
    ToPrimitive = "toPrimitive" / 2,
    /// `join(array, separator)`, Array.prototype.join.
    Join = "join" / 2,
    /// `defineProperty(target, key, attributes)`.
    DefineProperty = "defineProperty" / 3,
    /// `defineProperties(target, properties)`.
    DefineProperties = "defineProperties" / 2,
    /// `create(prototype, properties)`, Object.create.
    Create = "create" / 2,
    /// `assign(target, sources)`, Object.assign with its sources in an array.
    Assign = "assign" / 2,
    /// `stringify(value, replacer)`, JSON.stringify.
    Stringify = "stringify" / 2,
    /// `bytes(source, offset, length)`, `new Uint8Array`.
    Bytes = "bytes" / 3,
    /// `bytesFrom(source, map, self)`, `Uint8Array.from`.
    BytesFrom = "bytesFrom" / 3,
    /// `argumentList(target, list)`, the callable check and CreateListFromArrayLike of
    /// `Function.prototype.apply`.
    ArgumentList = "argumentList" / 2,
    /// `openIterator(source, arrayLike)`, open a dynamic iterable or array-like.
    OpenIterator = "openIterator" / 2,
    /// `stepIterator(state, position)`, advance a dynamic iterator opened by `openIterator`.
    StepIterator = "stepIterator" / 2,
    /// `iteratorValue(state)`, read the current element from a dynamic iterator state.
    IteratorValue = "iteratorValue" / 1,
    /// `closeIterator(state, abrupt)`, close a dynamic iterator on early loop exit.
    CloseIterator = "closeIterator" / 2,
    /// `toStringTag(value)`, accessor-aware `Symbol.toStringTag` read for
    /// `Object.prototype.toString`.
    ToStringTag = "toStringTag" / 1,
    /// `errorToString(error)`, Error.prototype.toString.
    ErrorToString = "errorToString" / 1,
    /// `stackAccessors()`, the getter and setter of an error's `stack`. The initializer calls it.
    StackAccessors = "stackAccessors" / 0,
    /// `overrides(members)`, the getters and setters `node --frozen-intrinsics` shows for the
    /// built-in prototypes' configurable data properties, which `members` lists. The initializer
    /// calls it, not guest code.
    Overrides = "overrides" / 1,
    /// `fromEntries(entries)`, Object.fromEntries.
    FromEntries = "fromEntries" / 1,
    /// `groupBy(items, callback)`, Object.groupBy.
    GroupBy = "groupBy" / 2,
    /// `heritage(parent, constructor)`, the prototype that a class whose `extends` clause gives
    /// `parent` inherits, after ClassDefinitionEvaluation's checks.
    Heritage = "heritage" / 2,
}

/// The [Runtime] functions an instance calls, one bit each.
pub(crate) type RuntimeDemand = u64;

impl Runtime {
    pub(crate) const fn bit(self) -> RuntimeDemand {
        1 << (self as u8)
    }

    pub(super) const fn for_intrinsic(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonDefineProperty => Some(Self::DefineProperty),
            JsonDefineProperties => Some(Self::DefineProperties),
            JsonCreateWith => Some(Self::Create),
            JsonArrayJoin => Some(Self::Join),
            JsonBytesNew => Some(Self::Bytes),
            JsonString | JsonToNumber | JsonNumberCall => Some(Self::ToPrimitive),
            JsonObjectToString => Some(Self::ToStringTag),
            JsonErrorToString => Some(Self::ErrorToString),
            _ => None,
        }
    }
}

/// A value for each [Runtime] function.
#[derive(Clone, Copy)]
pub(crate) struct Runtimes<T>([Option<T>; Runtime::ALL.len()]);

impl<T: Copy> Default for Runtimes<T> {
    fn default() -> Self {
        Self([None; Runtime::ALL.len()])
    }
}

impl<T: Copy> Runtimes<T> {
    pub(crate) fn get(&self, function: Runtime) -> Option<T> {
        self.0.get(function as usize).copied().flatten()
    }

    pub(crate) fn and_then<U: Copy>(self, mut f: impl FnMut(T) -> Option<U>) -> Runtimes<U> {
        Runtimes(self.0.map(|value| value.and_then(&mut f)))
    }
}

impl<'h> Solver<'h, '_> {
    /// Whether `caller` runs with native operations in place of runtime calls: a function of the
    /// runtime module other than a built-in member, which runs as source code does.
    fn runs_natively(&self, caller: InstanceId) -> bool {
        let instance = &self.instances[caller];
        self.index.in_runtime(instance.template) && instance.invocation != Invocation::Builtin
    }

    /// Instantiate one `runtime.ts` function with dynamic arguments, parented to `caller`.
    pub(super) fn demand_runtime(&mut self, caller: InstanceId, function: Runtime) -> Result<()> {
        if self.runs_natively(caller) {
            return Ok(());
        }
        let bit = function.bit();
        if self.runtime_demand[caller] & bit != 0 {
            return Ok(());
        }
        self.runtime_demand[caller] |= bit;
        if self.runtime.get(function).is_none() {
            self.instantiate_runtime(function, Some(caller))?;
        }
        Ok(())
    }

    /// Instantiate `function`, which the initializer calls, without a caller, so it stays live.
    pub(super) fn request_init_runtime(&mut self, function: Runtime) -> Result<()> {
        if self.runtime.get(function).is_none() {
            self.instantiate_runtime(function, None)?;
        }
        Ok(())
    }

    /// The template of the `runtime.ts` function `name`.
    pub(super) fn runtime_template(&self, name: &str) -> Result<TemplateId> {
        let binding = crate::modules::runtime_function(name);
        (self.index.views.iter_enumerated())
            .find(|(_, view)| view.kind == TemplateKind::Function && view.name == binding)
            .map(|(id, _)| id)
            .ok_or_else(|| Diagnostic::internal(format!("runtime.ts has no {name}")))
    }

    fn instantiate_runtime(&mut self, function: Runtime, caller: Option<InstanceId>) -> Result<()> {
        let (name, arity) = function.signature();
        let template = self.runtime_template(name)?;
        let args = vec![Ty::DYNAMIC; arity];
        let instance = self.request_instance(InstanceReq::new(template, &args, caller))?;
        let slot = (self.runtime.0)
            .get_mut(function as usize)
            .ok_or_else(|| Diagnostic::internal("runtime function out of range"))?;
        *slot = Some(instance);
        Ok(())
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
        if self.facts.guest_hooks {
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

    /// `new Uint8Array(source)`, or `Uint8Array.from(source, map, self)` at `expr`. A source of
    /// [Self::native_bytes] makes the view natively; another source, and every mapped one,
    /// makes it in `runtime.ts`, which reads an object as %TypedArray%.from does. The site
    /// records which, for lowering.
    pub(super) fn eval_bytes(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        source: &'h Expr,
    ) -> Result<()> {
        let (items, map, this, function) = match expr {
            Expr::Uint8ArrayFrom(_) => {
                let (items, map, this) = hir_compat::bytes_from(source);
                (items, map, this, Runtime::BytesFrom)
            }
            _ => (source, None, None, Runtime::Bytes),
        };
        let ty = self.eval_expr(s, items)?;
        for operand in map.into_iter().chain(this) {
            self.eval_coerced(s, operand, Ty::DYNAMIC)?;
        }
        let native =
            map.is_none() && this.is_none() && self.native_bytes(ty, function == Runtime::Bytes);
        let runtime = (!native).then_some(function);
        self.record_site(s.inst, expr, SiteResolution::Bytes(runtime));
        if native {
            return Ok(());
        }
        self.record_coercion(s.inst, items, ty, Ty::DYNAMIC);
        self.demand_runtime(s.inst, function)
    }

    /// Whether a byte view of a source of type `ty` is made natively: of an array of numbers or
    /// a byte view, and with `construct`, as `new Uint8Array` takes them, of a length or a buffer.
    pub(super) fn native_bytes(&self, ty: Ty, construct: bool) -> bool {
        let number = |ty| ty == Ty::BOTTOM || self.is_index(ty);
        match self.types.kind(ty) {
            TyKind::Array(element) => number(element),
            TyKind::Named(name) => match name.get(self.ctx).as_str() {
                "Uint8Array" => true,
                "ArrayBuffer" => construct,
                _ => false,
            },
            _ => construct && number(ty),
        }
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
                self.record_coercion(s.inst, arg, ty, Ty::DYNAMIC);
                operands.push((arg, ty));
            }
        }
        self.observe_reflectively(s.inst, op, Some(&operands))?;
        if let Some(function) = Runtime::for_intrinsic(op) {
            self.demand_guest_runtime(s.inst, function)?;
        }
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
            if let Some(template) = self.member_function(ty, BuiltinKey::Name(key), &[])? {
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
                | ArrayConcat
                | MapGet
                | MapSet
                | MapHas
                | MapDelete
                | SetAdd
                | SetHas
                | SetDelete
                | SetDifference
                | SetIntersection
                | SetUnion
                | SetSymmetricDifference
                | SetIsSubsetOf
                | SetIsSupersetOf
                | SetIsDisjointFrom
        ) && (method.callback().is_none() || matches!(method, ArraySort | ArrayToSorted))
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
