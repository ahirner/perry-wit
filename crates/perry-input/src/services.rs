/// Declares [Runtime], each function by its name in `runtime.ts`.
macro_rules! runtime_functions {
    ($($(#[doc = $doc:literal])* $function:ident = $name:literal,)*) => {
        #[repr(u8)]
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub enum Runtime {
            $($(#[doc = $doc])* $function,)*
        }

        impl Runtime {
            pub fn name(self) -> &'static str {
                match self {
                    $(Self::$function => $name,)*
                }
            }
        }
    };
}

runtime_functions! {
    Stringify = "stringify",
    RunFinalizers = "runFinalizers",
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
    pub fn uses_primitive_conversion(self) -> bool {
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

    pub const fn implementation(op: perry_mir::Intrinsic) -> Option<Self> {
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

    pub const fn for_intrinsic(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonString | JsonDisplay | JsonToNumber | JsonNumberCall => Some(Self::ToPrimitive),
            _ => Self::implementation(op),
        }
    }
}
