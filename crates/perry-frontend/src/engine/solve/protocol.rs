use super::{Inputs, InstanceId, IteratorTargets, Result, Runtime, Solver};
impl Solver<'_, '_> {
    pub(super) fn resolve_runtime(
        &mut self,
        caller: InstanceId,
        function: Runtime,
        inputs: &Inputs<'_>,
    ) -> Result<InstanceId> {
        let target = self.runtime_instance(function, Some(caller))?;
        let reason = self.callee_throws(caller, target);
        self.raise_type(reason);
        let site = self.facts.site(caller);
        self.link_call((caller, site), target, inputs);
        Ok(target)
    }

    pub(super) fn plan_iteration(&mut self, caller: InstanceId) -> Result<()> {
        let site = self.facts.site(caller);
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
