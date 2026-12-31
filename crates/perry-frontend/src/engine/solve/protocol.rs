use super::{Inputs, InstanceId, Result, Runtime, Solver};
use crate::engine::types::{ExprIdx, IdxVec};
use std::collections::BTreeMap;

/// A guest iterator always has all four methods.
#[derive(Clone, Copy)]
pub(crate) struct IteratorTargets {
    pub(crate) open: InstanceId,
    pub(crate) step: InstanceId,
    pub(crate) value: InstanceId,
    pub(crate) close: InstanceId,
}

type Sites<K, V> = BTreeMap<(Option<ExprIdx>, K), V>;

fn at<K: Copy + Ord, V: Copy>(map: &Sites<K, V>, site: Option<ExprIdx>, key: K) -> Option<V> {
    map.get(&(site, key))
        .or_else(|| map.get(&(None, key)))
        .copied()
}

#[derive(Default)]
pub(crate) struct GeneratedCalls {
    pub(super) by_body: IdxVec<InstanceId, Sites<Runtime, InstanceId>>,
    pub(super) iterations: Sites<InstanceId, IteratorTargets>,
    pub(in crate::engine) shared: BTreeMap<Runtime, InstanceId>,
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
        at(&self.iterations, site, caller)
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
        at(&self.by_body[caller?], site, function)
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
        calls.insert((site, caller), targets);
        Ok(())
    }
}
