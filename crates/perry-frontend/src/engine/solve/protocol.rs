use super::{Inputs, InstanceId, Result, Solver};
use crate::engine::types::{ExprIdx, Idx};
use std::collections::BTreeMap;

/// Declares [Runtime], each function by its name in `runtime.ts`.
macro_rules! runtime_functions {
    ($($(#[doc = $doc:literal])* $function:ident = $name:literal,)*) => {
        #[repr(u8)]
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
    LooseEqual = "looseEqual",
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
    /// `reflectDefineProperty(target, key, attributes)`.
    ReflectDefineProperty = "reflectDefineProperty",
    /// `defineProperties(target, properties)`.
    DefineProperties = "defineProperties",
    /// `create(prototype, properties)`, Object.create.
    Create = "create",
    /// `assign(target, sources)`, Object.assign with its sources in an array.
    Assign = "assign",
    CopyProperties = "copyProperties",
    CloneData = "cloneData",
    EvaluatedData = "evaluatedData",
    /// `argumentList(target, list)`, the callable check and CreateListFromArrayLike of
    /// `Function.prototype.apply`.
    ArgumentObject = "argumentObject",
    /// `incompatibleReceiver(receiver, member)`, which throws the `TypeError` of a built-in method.
    IncompatibleReceiver = "incompatibleReceiver",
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
    InstallObjectAccessors = "installObjectAccessors",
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
    AssignIndexedProperty = "assignIndexedProperty",
    SetSuper = "setSuper",
}

impl Runtime {
    pub(super) fn uses_primitive_conversion(self) -> bool {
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

/// A guest iterator always has all four methods.
#[derive(Clone, Copy)]
pub(crate) struct IteratorTargets {
    pub(crate) open: InstanceId,
    pub(crate) step: InstanceId,
    pub(crate) value: InstanceId,
    pub(crate) close: InstanceId,
}

pub(super) type Sites<V> = BTreeMap<(Option<u32>, u32), V>;

pub(super) fn position(expr: Option<ExprIdx>) -> Option<u32> {
    expr.map(Idx::raw)
}

pub(super) fn at<V: Copy>(map: &Sites<V>, site: Option<ExprIdx>, key: u32) -> Option<V> {
    match map.get(&(position(site), key)) {
        None if site.is_some() => map.get(&(None, key)).copied(),
        target => target.copied(),
    }
}

impl Solver<'_, '_> {
    pub(super) fn generated_site(&self, caller: InstanceId) -> Option<ExprIdx> {
        match self.facts.subscriptions.active {
            Some((owner, site)) if owner == caller => site,
            _ => None,
        }
    }

    pub(super) fn resolve_runtime(
        &mut self,
        caller: InstanceId,
        function: Runtime,
        inputs: &Inputs<'_>,
    ) -> Result<InstanceId> {
        let target = self.runtime_instance(function, Some(caller))?;
        let reason = self.callee_throws(caller, target);
        self.raise_type(reason);
        let site = self.generated_site(caller);
        self.link_call((caller, site), target, inputs);
        Ok(target)
    }

    pub(super) fn plan_iteration(&mut self, caller: InstanceId) -> Result<()> {
        let site = self.generated_site(caller);
        let inputs = Inputs::of(None);
        let targets = IteratorTargets {
            open: self.resolve_runtime(caller, Runtime::OpenIterator, &inputs)?,
            step: self.resolve_runtime(caller, Runtime::StepIterator, &inputs)?,
            value: self.resolve_runtime(caller, Runtime::IteratorValue, &inputs)?,
            close: self.resolve_runtime(caller, Runtime::CloseIterator, &inputs)?,
        };
        let calls = &mut self.generated_calls.iterations;
        calls.insert((position(site), caller.raw()), targets);
        Ok(())
    }
}
