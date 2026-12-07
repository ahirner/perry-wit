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
    const ALL: [Self; 16] = [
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
    /// Instantiate one `runtime.ts` function with dynamic arguments, parented to `caller`
    /// (`None` makes it an unconditional root).
    pub(super) fn request_runtime_fn(
        &mut self,
        function: Runtime,
        caller: Option<InstanceId>,
    ) -> Result<InstanceId> {
        if let Some(instance) = self.runtime.get(function) {
            if let Some(caller) = caller {
                self.runtime_deps.push((caller, instance));
            } else {
                self.instances[instance].caller = None;
            }
            return Ok(instance);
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
        let instance = self.request_instance(InstanceReq::new(template, &args, caller))?;
        let slot = (self.runtime.0)
            .get_mut(function as usize)
            .ok_or_else(|| Diagnostic::internal("runtime function out of range"))?;
        *slot = Some(instance);
        if let Some(caller) = caller {
            self.runtime_deps.push((caller, instance));
        }
        Ok(instance)
    }

    /// Instantiate the runtime functions with dynamic arguments once the program boxes its
    /// first guest function, or a built-in one once it stores dynamic values where conversions
    /// look ([Self::place]): from then on a conversion can reach a function value. An instance
    /// has no caller, so it stays live; code generation drops the ones no code calls.
    pub(super) fn request_runtime(&mut self) -> Result<()> {
        if self.runtime_all {
            return Ok(());
        }
        self.runtime_all = true;
        for function in Runtime::ALL {
            self.request_runtime_fn(function, None)?;
        }
        Ok(())
    }

    /// Records that the program stores a value of type `value` in a property, a descriptor or a
    /// prototype, where a getter, a `toJSON` or a conversion method is looked up. A dynamic value
    /// can be a boxed built-in function, so from then on boxed built-ins need the runtime too.
    /// Without such a store a built-in function stays on its home, whose conversions are native;
    /// a copy (`{ ...value }`, `Object.assign`) moves only stored values or the fields of a
    /// descriptor, which a conversion looks up only once installed.
    pub(super) fn place(&mut self, value: Ty) -> Result<()> {
        if self.places_dynamic || !self.types.alternatives(&value).contains(&Ty::DYNAMIC) {
            return Ok(());
        }
        self.places_dynamic = true;
        if self.boxed.is_empty() {
            return Ok(());
        }
        self.request_runtime()
    }
}
