//! Call bindings retain one mismatch count per candidate. A changed port adjusts only its coordinate.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Signature<A = ArgumentDomain, R = ResultDomain> {
    pub(super) args: Box<[A]>,
    pub(super) results: Box<[R]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Key {
    pub(super) body: usize,
    pub(super) signature: Signature,
    pub(super) specialize: bool,
}

fn mismatches<T: Eq>(a: &[T], b: &[T]) -> usize {
    a.len().abs_diff(b.len())
        + a.iter()
            .zip(b)
            .filter(|(left, right)| left != right)
            .count()
}

impl Signature {
    fn distance(&self, other: &Self) -> usize {
        mismatches(&self.args, &other.args) + mismatches(&self.results, &other.results)
    }
}

#[derive(Default)]
pub(super) struct Family {
    precise: Vec<usize>,
    summary: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Status {
    /// The argument at this position has no value yet.
    Waiting(usize),
    /// The call gets a context although an argument never gets a value.
    Forced,
    Current(usize),
    Stale(usize),
}

pub(super) struct Binding {
    status: Status,
    distances: Vec<usize>,
}

impl Default for Binding {
    fn default() -> Self {
        Self {
            status: Status::Waiting(0),
            distances: Vec::new(),
        }
    }
}

impl Binding {
    pub(super) fn child(&self) -> Option<usize> {
        match self.status {
            Status::Current(child) | Status::Stale(child) => Some(child),
            Status::Waiting(_) | Status::Forced => None,
        }
    }

    fn stop_waiting(&mut self) -> bool {
        let waiting = matches!(self.status, Status::Waiting(_));
        if waiting {
            self.status = Status::Forced;
        }
        waiting
    }

    fn ready(&mut self, call: &Operation, values: &HMap<Value, ValueState>) -> bool {
        let start = match self.status {
            Status::Current(_) => return false,
            Status::Stale(_) | Status::Forced => return true,
            Status::Waiting(start) => start,
        };
        for i in start..call.get_num_operands() {
            if values
                .get(&call.get_operand(i))
                .is_none_or(|v| v.facts().domain == Fact::Bottom)
            {
                self.status = Status::Waiting(i);
                return false;
            }
        }
        true
    }

    fn observe<T: Eq>(
        &mut self,
        family: &Family,
        keys: &[Key],
        before: T,
        after: T,
        expected: impl Fn(&Signature) -> Option<&T>,
    ) {
        if before == after {
            return;
        }
        let Some(child) = self.child() else { return };
        for (&id, distance) in family.precise.iter().zip(&mut self.distances) {
            let wanted = expected(&keys[id].signature);
            *distance += usize::from(wanted == Some(&before));
            *distance -= usize::from(wanted == Some(&after));
        }
        self.status = Status::Stale(child);
    }

    pub(super) fn refresh(
        &mut self,
        port: Port,
        contract: Contract<'_>,
        before: ValueState,
        after: ValueState,
        family: &Family,
        keys: &[Key],
    ) -> Option<(usize, Demand)> {
        match port {
            Port::Operand | Port::JoinedPromise | Port::Demand => {}
            Port::Input(i, kind) => {
                let input = |value| contract.input(i, kind, value);
                self.observe(family, keys, input(before), input(after), |s| s.args.get(i));
            }
            Port::Output(i) => {
                let output = |v: ValueState| contract.output(i, v.demand());
                self.observe(family, keys, output(before), output(after), |s| {
                    s.results.get(i)
                });
                return Some((i, after.demand()));
            }
        }
        None
    }
}

impl Body {
    fn summary(&self, ctx: &Context, result_count: usize) -> Signature {
        let is_async = crate::calls::is_async(ctx, &self.function);
        let args = self
            .parameters
            .iter()
            .enumerate()
            .map(|(idx, param)| {
                let ty = param.get_type(ctx);
                if let Some(integer) =
                    declared(self.declared_args(), idx).or_else(|| Integer::from_type(ctx, ty))
                {
                    return ArgumentDomain::Integer(integer);
                }
                // Unconstrained numbers stay lossless unless an async payload keeps its carrier.
                let number = crate::optional::present_type(ctx, ty);
                if !is_async && number.deref(ctx).is::<pliron::builtin::types::FP64Type>() {
                    ArgumentDomain::Numeric
                } else {
                    ArgumentDomain::Original
                }
            })
            .collect();
        let res_types = self.signature.deref(ctx).res_types();
        let results = (0..result_count)
            .map(|idx| {
                let integer = declared(self.declared_results(), idx)
                    .or_else(|| Integer::from_type(ctx, *res_types.get(idx)?));
                ResultDomain::declared(integer, is_async)
            })
            .collect();
        Signature { args, results }
    }
}

impl Solver {
    pub(super) fn bind_unreached(&mut self, ctx: &Context, id: usize, index: usize) -> Result<()> {
        let Constraint::Op { op, .. } = self.analysis.body(id).constraints[index] else {
            return Ok(());
        };
        let link = self.analysis.states[id].calls.get_mut(&op);
        if link.is_some_and(Binding::stop_waiting) {
            self.process(ctx, id, index)?;
        }
        Ok(())
    }

    pub(super) fn admit(
        &mut self,
        ctx: &Context,
        callee: usize,
        proposed: Signature,
    ) -> Result<usize> {
        let family = &mut self.families[callee];
        let fresh = self.analysis.keys.len();
        let signature = if family.precise.len() < self.limits.max_precise_contexts {
            family.precise.push(fresh);
            proposed
        } else {
            self.analysis.summarized_contexts += 1;
            let summary = self.analysis.bodies[callee].summary(ctx, proposed.results.len());
            let prior = family
                .precise
                .iter()
                .copied()
                .find(|&id| self.analysis.keys[id].signature == summary);
            family.summary = Some(prior.unwrap_or(fresh));
            if let Some(id) = prior {
                return Ok(id);
            }
            summary
        };
        self.allocate_context(
            ctx,
            Key {
                body: callee,
                signature,
                specialize: true,
            },
        )
    }

    pub(super) fn select_call(
        &mut self,
        ctx: &Context,
        id: usize,
        op: Ptr<Operation>,
        callee: usize,
        asynchronous: bool,
    ) -> Result<Option<usize>> {
        let operation = op.deref(ctx);
        let state = &mut self.analysis.states[id];
        let link = state.calls.entry(op).or_default();
        if !link.ready(&operation, &state.values) {
            return Ok(link.child());
        }
        #[cfg(test)]
        {
            self.analysis.call_work.decisions += 1;
        }

        let contract = self.analysis.bodies[callee].contract(asynchronous);
        #[cfg(test)]
        let slots = std::cell::Cell::new(0);
        let value = |v| {
            #[cfg(test)]
            slots.update(|count| count + 1);
            state.values.get(&v).copied().unwrap_or_default()
        };
        let signature = || {
            let args = operation
                .operands()
                .enumerate()
                .map(|(i, v)| contract.input(i, Argument::of(ctx, v), value(v)))
                .collect();
            let results = operation
                .results()
                .enumerate()
                .map(|(i, v)| contract.output(i, value(v).demand()))
                .collect();
            Signature { args, results }
        };
        let family = &self.families[callee];
        let additions = &family.precise[link.distances.len()..];
        let proposal = (!additions.is_empty()).then(|| {
            let requested = signature();
            link.distances.extend(
                additions
                    .iter()
                    .map(|&id| requested.distance(&self.analysis.keys[id].signature)),
            );
            requested
        });
        let next = if let Some(row) = link.distances.iter().position(|&n| n == 0) {
            let chosen = family.precise[row];
            link.status = Status::Current(chosen);
            chosen
        } else if let Some(summary) = family.summary {
            self.analysis.summarized_contexts += 1;
            link.status = Status::Current(summary);
            summary
        } else {
            let proposed = proposal.unwrap_or_else(signature);
            let fresh = self.admit(ctx, callee, proposed)?;
            if let Some(link) = self.analysis.states[id].calls.get_mut(&op) {
                link.status = Status::Current(fresh);
            }
            fresh
        };
        #[cfg(test)]
        {
            self.analysis.call_work.slots += slots.get();
        }
        Ok(Some(next))
    }
}
