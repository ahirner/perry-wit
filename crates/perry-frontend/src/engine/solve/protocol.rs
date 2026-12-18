use super::{InstanceId, Ty, events::Point};
use super::{
    Provenance, Value,
    property::{CallProbe, Probe},
    sites::{Actuals, Operation, Role, Site},
};
use crate::engine::types::ExprIdx;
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

/// A guest iterator always has all four methods.
#[derive(Clone, Copy)]
pub(crate) struct IteratorTargets {
    pub(crate) open: InstanceId,
    pub(crate) step: InstanceId,
    pub(crate) value: InstanceId,
    pub(crate) close: InstanceId,
}

pub(super) type Sites<K, V> = BTreeMap<(Option<ExprIdx>, K), V>;

pub(super) fn at<K: Ord + Copy, V: Copy>(
    map: &Sites<K, V>,
    site: Option<ExprIdx>,
    key: K,
) -> Option<V> {
    match map.get(&(site, key)) {
        None if site.is_some() => map.get(&(None, key)).copied(),
        target => target.copied(),
    }
}

pub(super) trait Planner: Sized {
    type Error;

    fn iterations(&mut self) -> &mut Sites<InstanceId, IteratorTargets>;

    fn active(&self) -> Option<(InstanceId, Option<Point>)>;

    fn generated_site(&self, caller: InstanceId) -> Option<ExprIdx> {
        match self.active() {
            Some((owner, Some(Point::Expression(expr)))) if owner == caller => Some(expr),
            _ => None,
        }
    }

    fn resolve_runtime(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<InstanceId, Self::Error>;

    fn plan_iteration(&mut self, caller: InstanceId) -> Result<(), Self::Error> {
        let site = self.generated_site(caller);
        let targets = IteratorTargets {
            open: self.resolve_runtime(caller, Runtime::OpenIterator)?,
            step: self.resolve_runtime(caller, Runtime::StepIterator)?,
            value: self.resolve_runtime(caller, Runtime::IteratorValue)?,
            close: self.resolve_runtime(caller, Runtime::CloseIterator)?,
        };
        self.iterations().insert((site, caller), targets);
        Ok(())
    }
}

pub(super) trait Evaluate: Planner {
    type Home: Copy;

    fn probe(&mut self, owner: InstanceId, source: Provenance, probe: Probe) -> Option<CallProbe>;

    fn reenter(&mut self, owner: InstanceId, source: Provenance);

    fn apply_instance(
        &mut self,
        actuals: Actuals<'_, Self::Home>,
        role: Role,
        target: InstanceId,
    ) -> Provenance;

    fn apply_generated(
        &mut self,
        caller: InstanceId,
        expr: Option<ExprIdx>,
        function: Runtime,
        target: InstanceId,
        args: &[Value],
    ) -> Provenance {
        let site = Site::new(caller, Operation::Generated(expr, function));
        self.apply_instance(
            Actuals {
                site,
                receiver: Provenance::EMPTY,
                function: Provenance::EMPTY,
                args,
                spread: None,
                reject: None,
            },
            Role::Call(0),
            target,
        )
    }

    fn implicit_next(&mut self, owner: InstanceId, source: Provenance) -> Provenance {
        let index = self.generated_site(owner);
        let Some(targets) = at(self.iterations(), index, owner) else {
            return Provenance::EMPTY;
        };
        match self.probe(owner, source, Probe::Iterator) {
            None => return Provenance::EMPTY,
            Some(CallProbe::Opaque) => {
                self.reenter(owner, source);
                return Provenance::UNKNOWN;
            }
            Some(CallProbe::Known) => {}
        }
        let state = Value::dynamic(self.apply_generated(
            owner,
            index,
            Runtime::OpenIterator,
            targets.open,
            &[Value::dynamic(source), Value::scalar(Ty::BOOLEAN)],
        ));
        self.apply_generated(
            owner,
            index,
            Runtime::StepIterator,
            targets.step,
            &[state, Value::scalar(Ty::NUMBER)],
        );
        let item = self.apply_generated(
            owner,
            index,
            Runtime::IteratorValue,
            targets.value,
            &[state],
        );
        self.apply_generated(
            owner,
            index,
            Runtime::CloseIterator,
            targets.close,
            &[state, Value::scalar(Ty::BOOLEAN)],
        );
        item
    }
}
