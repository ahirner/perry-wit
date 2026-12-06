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
}

impl Runtime {
    const ALL: [Self; 8] = [
        Self::ToPrimitive,
        Self::Join,
        Self::DefineProperty,
        Self::DefineProperties,
        Self::Create,
        Self::Assign,
        Self::Stringify,
        Self::Bytes,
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

    pub(crate) fn map<U: Copy>(self, mut f: impl FnMut(T) -> U) -> Runtimes<U> {
        Runtimes(self.0.map(|value| value.map(&mut f)))
    }
}

impl Solver<'_, '_> {
    /// Instantiate the runtime functions with dynamic arguments once the program boxes its
    /// first guest function: from then on a dynamic value can reach guest code. An instance
    /// has no caller, so it stays live; code generation drops the ones no code calls.
    pub(super) fn request_runtime(&mut self) -> Result<()> {
        if self.runtime.get(Runtime::ToPrimitive).is_some() {
            return Ok(());
        }
        for function in Runtime::ALL {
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
            let instance = self.request_instance(InstanceReq::new(template, &args, None))?;
            let slot = (self.runtime.0)
                .get_mut(function as usize)
                .ok_or_else(|| Diagnostic::internal("runtime function out of range"))?;
            *slot = Some(instance);
        }
        Ok(())
    }
}
