use super::{
    InstanceId, Ty,
    events::{DynamicSource, Point},
};
use super::{
    Provenance, Value,
    property::{CallProbe, Probe},
    sites::{Actuals, Operation, Role, Site},
};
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
    AssignPropertyWithLength = "assignPropertyWithLength",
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

pub(super) type CallSite = (InstanceId, Option<ExprIdx>);
pub(super) type Sites<V> = BTreeMap<(Option<u32>, u32), V>;

#[cfg_attr(verus_keep_ghost, verus_spec(returns ordinal(expr)))]
pub(super) fn position(expr: Option<ExprIdx>) -> Option<u32> {
    expr.map(Idx::raw)
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires btree_map_inv(map), returns at_site(map@, site, key)))]
pub(super) fn at<V: Copy>(map: &Sites<V>, site: Option<ExprIdx>, key: u32) -> Option<V> {
    match map.get(&(position(site), key)) {
        None if site.is_some() => map.get(&(None, key)).copied(),
        target => target.copied(),
    }
}

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as PlanModel;

pub(super) trait Planner: PlanModel {
    type Error;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures *out == old(self).routes(), *final(out) == final(self).routes(), final(self).events() == old(self).events(), final(self).active_site() == old(self).active_site()))]
    fn iterations(&mut self) -> &mut Sites<IteratorTargets>;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.active_site()))]
    fn active(&self) -> Option<(InstanceId, Option<Point>)>;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns(caller, point(self, caller))))]
    fn generated_site(&self, caller: InstanceId) -> CallSite {
        let expr = match self.active() {
            Some((owner, Some(Point::Expression(expr)))) if owner == caller => Some(expr),
            _ => None,
        };
        (caller, expr)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Ok(target) ==> emitted(old(self), final(self), Event::Link(caller, function, target))))]
    fn resolve_runtime(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<InstanceId, Self::Error>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires ready(old(self)), ensures planned(old(self), final(self), caller, out)))]
    fn plan_iteration(&mut self, caller: InstanceId) -> Result<(), Self::Error> {
        let (_, site) = self.generated_site(caller);
        let targets = IteratorTargets {
            open: self.resolve_runtime(caller, Runtime::OpenIterator)?,
            step: self.resolve_runtime(caller, Runtime::StepIterator)?,
            value: self.resolve_runtime(caller, Runtime::IteratorValue)?,
            close: self.resolve_runtime(caller, Runtime::CloseIterator)?,
        };
        self.iterations()
            .insert((position(site), caller.raw()), targets);
        Ok(())
    }
}

pub(super) trait Evaluate: Planner {
    type Home: Copy;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures emitted(old(self), final(self), Event::Probe(owner, source, probe, out))))]
    fn lookup(&mut self, owner: InstanceId, source: Provenance, probe: Probe) -> Option<CallProbe>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures emitted(old(self), final(self), Event::Source(owner, source, out))))]
    fn observes(&mut self, owner: InstanceId, source: DynamicSource) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures resolved(old(self).events(), final(self).events(), owner, source, probe, out)))]
    fn probe(&mut self, owner: InstanceId, source: Provenance, probe: Probe) -> Option<CallProbe> {
        let found = self.lookup(owner, source, probe);
        match (probe, found) {
            (Probe::Iterator, Some(CallProbe::Opaque))
                if !self.observes(owner, DynamicSource::UnboundIteratorWrite) =>
            {
                None
            }
            _ => found,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures exists |r: Option<CallProbe>|
        #[trigger] resolved(old(self).events(), final(self).events(), reader, objects, probe, r) && out == r.is_some()))]
    fn has_property(&mut self, reader: InstanceId, objects: Provenance, probe: Probe) -> bool {
        self.probe(reader, objects, probe).is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures emitted(old(self), final(self), Event::Reentry(owner, source))))]
    fn reenter(&mut self, owner: InstanceId, source: Provenance);

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures emitted(old(self), final(self), imported(actuals, role, target, out))))]
    fn apply_instance(
        &mut self,
        actuals: Actuals<'_, Self::Home>,
        role: Role,
        target: InstanceId,
    ) -> Provenance;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures emitted(old(self), final(self), Event::Import(site, function, target, args@, out))))]
    fn apply_generated(
        &mut self,
        site: CallSite,
        function: Runtime,
        target: InstanceId,
        args: &[Value],
    ) -> Provenance {
        let site = Site::new(site.0, Operation::Generated(site.1, function));
        self.apply_instance(Actuals::plain(site, args), Role::Call(0), target)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires ready(old(self)), ensures planned_iteration(old(self), final(self), owner, source, out)))]
    fn implicit_next(&mut self, owner: InstanceId, source: Provenance) -> Provenance {
        let site = self.generated_site(owner);
        let Some(targets) = at(self.iterations(), site.1, owner.raw()) else {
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
        use Runtime::*;
        let flag = Value::scalar(Ty::BOOLEAN);
        let state = Value::dynamic(self.apply_generated(
            site,
            OpenIterator,
            targets.open,
            &[Value::dynamic(source), flag],
        ));
        self.apply_generated(
            site,
            StepIterator,
            targets.step,
            &[state, Value::scalar(Ty::NUMBER)],
        );
        let item = self.apply_generated(site, IteratorValue, targets.value, &[state]);
        self.apply_generated(site, CloseIterator, targets.close, &[state, flag]);
        item
    }
}
