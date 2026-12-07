//! Functions of the runtime module, `runtime.ts`. Generated code calls them where a dynamic
//! value can reach guest code: a getter, a `toJSON` method or a conversion method. The Rust
//! runtime cannot make such calls, since the collector runs only at guest safe points.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Runtime {
    /// `toPrimitive(value, hint)`, ToPrimitive with hint `"default"`, `"number"` or `"string"`.
    ToPrimitive,
    /// `join(array, separator)`, Array.prototype.join.
    Join,
    /// `defineProperty(target, key, attributes)`.
    DefineProperty,
    /// `defineProperties(target, properties)`.
    DefineProperties,
    /// `create(prototype, properties)`, Object.create.
    Create,
    /// `assign(target, sources)`, Object.assign with its sources in an array.
    Assign,
    /// `stringify(value, replacer)`, JSON.stringify.
    Stringify,
    /// `bytes(source, offset, length)`, `new Uint8Array`.
    Bytes,
    /// `argumentList(target, list)`, the callable check and CreateListFromArrayLike of
    /// `Function.prototype.apply`.
    ArgumentList,
    /// `openIterator(source, arrayLike)`, open a dynamic iterable or array-like.
    OpenIterator,
    /// `stepIterator(state, position)`, advance a dynamic iterator opened by `openIterator`.
    StepIterator,
    /// `iteratorValue(state)`, read the current element from a dynamic iterator state.
    IteratorValue,
    /// `closeIterator(state, abrupt)`, close a dynamic iterator on early loop exit.
    CloseIterator,
    /// `arrayIterLength(source)`, accessor-aware length for `%ArrayIterator%.prototype.next`.
    ArrayIterLength,
    /// `arrayIterValue(source, encoded)`, accessor-aware step result for `%ArrayIterator%.prototype.next`.
    ArrayIterValue,
    /// `toStringTag(value)`, accessor-aware `Symbol.toStringTag` read for `Object.prototype.toString`.
    ToStringTag,
}

impl Runtime {
    pub(super) const ALL: [Self; 16] = [
        Self::ToPrimitive,
        Self::Join,
        Self::DefineProperty,
        Self::DefineProperties,
        Self::Create,
        Self::Assign,
        Self::Stringify,
        Self::Bytes,
        Self::ArgumentList,
        Self::OpenIterator,
        Self::StepIterator,
        Self::IteratorValue,
        Self::CloseIterator,
        Self::ArrayIterLength,
        Self::ArrayIterValue,
        Self::ToStringTag,
    ];

    pub(crate) const fn bit(self) -> u16 {
        1u16 << (self as u8)
    }

    pub(super) const fn for_intrinsic(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonDefineProperty => Some(Self::DefineProperty),
            JsonDefineProperties => Some(Self::DefineProperties),
            JsonCreate => Some(Self::Create),
            JsonArrayJoin => Some(Self::Join),
            JsonBytesNew => Some(Self::Bytes),
            JsonString | JsonToNumber | JsonNumberCall => Some(Self::ToPrimitive),
            JsonObjectToString => Some(Self::ToStringTag),
            _ => None,
        }
    }

    /// The function's name in `runtime.ts` and its parameter count.
    fn signature(self) -> (&'static str, usize) {
        match self {
            Self::ToPrimitive => ("toPrimitive", 2),
            Self::Join => ("join", 2),
            Self::DefineProperty => ("defineProperty", 3),
            Self::DefineProperties => ("defineProperties", 2),
            Self::Create => ("create", 2),
            Self::Assign => ("assign", 2),
            Self::Stringify => ("stringify", 2),
            Self::Bytes => ("bytes", 3),
            Self::ArgumentList => ("argumentList", 2),
            Self::OpenIterator => ("openIterator", 2),
            Self::StepIterator => ("stepIterator", 2),
            Self::IteratorValue => ("iteratorValue", 1),
            Self::CloseIterator => ("closeIterator", 2),
            Self::ArrayIterLength => ("arrayIterLength", 1),
            Self::ArrayIterValue => ("arrayIterValue", 2),
            Self::ToStringTag => ("toStringTag", 1),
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

impl Solver<'_, '_> {
    /// Instantiate one `runtime.ts` function with dynamic arguments, parented to `caller`.
    pub(super) fn demand_runtime(&mut self, caller: InstanceId, function: Runtime) -> Result<()> {
        if self.reads_enumerable_keys(caller) {
            return Ok(());
        }
        let bit = function.bit();
        if self.runtime_demand[caller] & bit != 0 {
            return Ok(());
        }
        self.runtime_demand[caller] |= bit;
        if self.runtime.get(function).is_some() {
            return Ok(());
        }
        let (name, arity) = function.signature();
        let binding = crate::modules::runtime_function(name);
        let template = self
            .index
            .views
            .iter_enumerated()
            .find(|(_, view)| view.kind == TemplateKind::Function && view.name == binding)
            .map(|(id, _)| id)
            .ok_or_else(|| Diagnostic::internal(format!("runtime.ts has no {name}")))?;
        let args = vec![Ty::DYNAMIC; arity];
        let instance = self.request_instance(InstanceReq::new(template, &args, Some(caller)))?;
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
        if self.reads_enumerable_keys(caller) {
            return Ok(());
        }
        self.subscriptions.read(caller, Fact::GuestHooks);
        if self.facts.guest_hooks {
            self.demand_runtime(caller, function)?;
        }
        Ok(())
    }

    /// Demand the dynamic iterator helpers for `caller` once guest hooks or iterator mutation exist.
    pub(super) fn demand_iter_runtime(&mut self, caller: InstanceId) -> Result<()> {
        if self.reads_enumerable_keys(caller) {
            return Ok(());
        }
        self.subscriptions.read(caller, Fact::GuestHooks);
        self.subscriptions.read(caller, Fact::MutatesIterator);
        if self.facts.guest_hooks || self.facts.mutates_iterator {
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

    /// Mark that a dynamic object's properties or prototypes may have been mutated.
    pub(super) fn mark_mutates_dynamic(&mut self) {
        if !self.facts.mutates_dynamic {
            self.facts.mutates_dynamic = true;
            self.facts.mark(Fact::MutatesDynamic);
        }
    }

    /// Mark that a built-in prototype (`Object.getPrototypeOf`, `.prototype`) has been observed.
    pub(super) fn mark_exposes_builtin_proto(&mut self) {
        if !self.facts.exposes_builtin_proto {
            self.facts.exposes_builtin_proto = true;
            self.facts.mark(Fact::ExposesBuiltinProto);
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
