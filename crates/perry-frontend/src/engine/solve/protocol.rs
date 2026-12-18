use super::{IdxVec, InstanceId, Ty, events::Point};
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
        #[cfg(verus_keep_ghost)]
        structural_equality!(Runtime);
        #[cfg_attr(verus_keep_ghost,derive(Structural))]
        #[repr(u8)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub(crate) enum Runtime {
            $($(#[doc = $doc])* $function,)*
        }

        crate::engine::types::order_by!(Runtime,f=>f as u8);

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

type Sites<K, V> = BTreeMap<(Option<ExprIdx>, K), V>;

pub(crate) struct GeneratedCalls {
    pub(super) by_body: IdxVec<InstanceId, Sites<Runtime, InstanceId>>,
    pub(super) iterations: Sites<InstanceId, IteratorTargets>,
    pub(in crate::engine) shared: BTreeMap<Runtime, InstanceId>,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires usable(map),ensures out==at_site(map@,site,key),
))]
fn at<K: Ord + Copy, V: Copy>(map: &Sites<K, V>, site: Option<ExprIdx>, key: K) -> Option<V> {
    match map.get(&(site, key)) {
        None if site.is_some() => map.get(&(None, key)).copied(),
        target => target.copied(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl GeneratedCalls {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.ready(),out.by_body@.len()==0,out.iterations@.is_empty(),out.shared@.is_empty()))]
    pub(super) fn new() -> Self {
        proof! { registry_keys(); }
        Self {
            by_body: IdxVec::new(),
            iterations: BTreeMap::new(),
            shared: BTreeMap::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).ready(),old(self).by_body@.len()<=u32::MAX,
        ensures final(self).extends(*old(self)),final(self).by_body@.len()==old(self).by_body@.len()+1,
    ))]
    pub(super) fn register_body(&mut self) {
        proof! { registry_keys(); }
        self.by_body.push(BTreeMap::new());
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.ready(),ensures out==self.protocol(caller,site),
    ))]
    pub(crate) fn iteration(
        &self,
        caller: InstanceId,
        site: Option<ExprIdx>,
    ) -> Option<IteratorTargets> {
        at(&self.iterations, site, caller)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.ready(),self.accepts(caller),ensures out==self.selected(caller,site,function),
    ))]
    pub(crate) fn target(
        &self,
        caller: Option<InstanceId>,
        site: Option<ExprIdx>,
        function: Runtime,
    ) -> Option<InstanceId> {
        if let Some(&target) = self.shared.get(&function) {
            return Some(target);
        }
        at(self.by_body.at(caller?), site, function)
    }
}

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as PlanModel;

pub(super) trait Planner: PlanModel {
    type Error;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures *out==old(self).routes(),*final(out)==final(self).routes(),old(self).log()==final(self).log(),
    ))]
    fn plans(&mut self) -> &mut GeneratedCalls;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.log().active))]
    fn active(&self) -> Option<(InstanceId, Option<Point>)>;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).routes().ready(),old(self).routes().accepts(caller),
        ensures linked(old(self),final(self),caller,function,out),
    ))]
    fn runtime_instance(
        &mut self,
        function: Runtime,
        caller: Option<InstanceId>,
    ) -> Result<InstanceId, Self::Error>;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures final(self).routes()==old(self).routes(),
            final(self).log()==old(self).log().record(Event::Observe(caller,target,out)),
    ))]
    fn failure(&mut self, caller: InstanceId, target: InstanceId) -> Ty;

    #[cfg_attr(verus_keep_ghost,verus_spec(
        ensures final(self).routes()==old(self).routes(),final(self).log()==old(self).log().record(Event::Raise(reason)),
    ))]
    fn raise(&mut self, reason: Ty);

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.log().point(caller)))]
    fn generated_site(&self, caller: InstanceId) -> Option<ExprIdx> {
        match self.active() {
            Some((owner, Some(Point::Expression(expr)))) if owner == caller => Some(expr),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires prepared(old(self),caller), ensures resolved(old(self),final(self),caller,function,out),
    ))]
    fn resolve_runtime(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<InstanceId, Self::Error> {
        let target = self.runtime_instance(function, Some(caller))?;
        let reason = self.failure(caller, target);
        self.raise(reason);
        proof! {assert(self.log().events =~= old(self).log().events+imports(caller,function,target,reason));}
        Ok(target)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires prepared(old(self),caller), ensures registered(old(self),final(self),caller,function,out),
    ))]
    fn plan_runtime_call(
        &mut self,
        caller: InstanceId,
        function: Runtime,
    ) -> Result<(Option<ExprIdx>, InstanceId), Self::Error> {
        let site = self.generated_site(caller);
        let target = self.resolve_runtime(caller, function)?;
        self.plans()
            .by_body
            .at_mut(caller)
            .insert((site, function), target);
        Ok((site, target))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires prepared(old(self),caller), ensures planned(old(self),final(self),caller,out),
    ))]
    fn plan_iteration(&mut self, caller: InstanceId) -> Result<(), Self::Error> {
        let site = self.generated_site(caller);
        let targets = IteratorTargets {
            open: self.resolve_runtime(caller, Runtime::OpenIterator)?,
            step: self.resolve_runtime(caller, Runtime::StepIterator)?,
            value: self.resolve_runtime(caller, Runtime::IteratorValue)?,
            close: self.resolve_runtime(caller, Runtime::CloseIterator)?,
        };
        self.plans().iterations.insert((site, caller), targets);
        Ok(())
    }
}

pub(super) trait Evaluate: Planner {
    type Home: Copy;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures final(self).log().events==old(self).log().events.push(Event::Probe(owner,source,probe,out)),
    ))]
    fn probe(&mut self, owner: InstanceId, source: Provenance, probe: Probe) -> Option<CallProbe>;

    #[cfg_attr(verus_keep_ghost,verus_spec(
        ensures final(self).log().events==old(self).log().events.push(Event::Reentry(owner,source)),
    ))]
    fn reenter(&mut self, owner: InstanceId, source: Provenance);

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures final(self).log().events==old(self).log().events.push(imported(actuals,role,target,out)),
    ))]
    fn apply_instance(
        &mut self,
        actuals: Actuals<'_, Self::Home>,
        role: Role,
        target: InstanceId,
    ) -> Provenance;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures final(self).log().events==old(self).log().events.push(Event::Import(caller,expr,function,target,args@,out)),
    ))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).routes().ready(),ensures planned_iteration(old(self),final(self),owner,source,out),
    ))]
    fn implicit_next(&mut self, owner: InstanceId, source: Provenance) -> Provenance {
        let index = self.generated_site(owner);
        let Some(targets) = self.plans().iteration(owner, index) else {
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
