use super::*;
use crate::scan::Position;

impl Argument {
    pub(super) fn of(ctx: &Context, value: Value) -> Self {
        let ty = value.get_type(ctx);
        let ty = ty.deref(ctx);
        if ty.is::<PromiseType>() {
            Self::Promise
        } else if ty.is::<crate::types::OptionalType>() {
            Self::Optional
        } else if ty.is::<crate::types::BigIntType>() {
            Self::BigInt
        } else {
            Self::Number
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Dependency {
    pub(super) constraint: usize,
    pub(super) port: Port,
}

pub(super) struct Callee<'a> {
    pub(super) ctx: &'a Context,
    pub(super) body: &'a Body,
}

impl binding::Summary for Callee<'_> {
    fn summary(&self, result_count: usize) -> Signature {
        let Self { ctx, body } = *self;
        let is_async = crate::calls::is_async(ctx, &body.function);
        let args = body
            .parameters
            .iter()
            .enumerate()
            .map(|(idx, param)| {
                let ty = param.get_type(ctx);
                if let Some(integer) =
                    declared(&body.declared_args, idx).or_else(|| Integer::from_type(ctx, ty))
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
        let res_types = body.signature.deref(ctx).res_types();
        let results = (0..result_count)
            .map(|idx| {
                let integer = declared(&body.declared_results, idx)
                    .or_else(|| Integer::from_type(ctx, *res_types.get(idx)?));
                let unknown = if is_async {
                    ResultDomain::Original
                } else {
                    ResultDomain::Inferred
                };
                integer.map_or(unknown, ResultDomain::Integer)
            })
            .collect();
        Signature { args, results }
    }
}

struct Call<'a> {
    ctx: &'a Context,
    operation: &'a Operation,
    values: &'a IMap<Value, ValueState>,
    #[cfg(test)]
    slots: std::cell::Cell<usize>,
}

impl Call<'_> {
    fn value(&self, operand: Value) -> ValueState {
        self.values.get(&operand).copied().unwrap_or_default()
    }
}

impl binding::Operands for Call<'_> {
    fn input_count(&self) -> usize {
        self.operation.get_num_operands()
    }
    fn output_count(&self) -> usize {
        self.operation.get_num_results()
    }
    fn state(&self, i: Position) -> ValueState {
        self.value(self.operation.get_operand(i.index()))
    }

    fn argument(&self, i: Position) -> (Argument, ValueState) {
        #[cfg(test)]
        self.slots.set(self.slots.get() + 1);
        let value = self.operation.get_operand(i.index());
        (Argument::of(self.ctx, value), self.value(value))
    }

    fn demand(&self, i: Position) -> Demand {
        #[cfg(test)]
        self.slots.set(self.slots.get() + 1);
        self.value(self.operation.get_result(i.index())).demand()
    }
}

impl Solver {
    pub(super) fn select_call(
        &mut self,
        ctx: &Context,
        id: usize,
        op: Ptr<Operation>,
        callee: &Identifier,
        asynchronous: bool,
    ) -> Result<Transition> {
        let state = &mut self.analysis.states[id];
        let link = state.calls.entry(op).or_default();
        let previous = link.child();
        let family = self.families.entry(callee.clone()).or_default();
        let operation = op.deref(ctx);
        let call = Call {
            ctx,
            operation: &operation,
            values: &state.values,
            #[cfg(test)]
            slots: std::cell::Cell::new(0),
        };
        let source = Callee {
            ctx,
            body: &self.analysis.bodies[callee],
        };
        let admission = link.resolve(
            &call,
            source.body.contract(asynchronous),
            family,
            &self.analysis.keys,
            self.limits.max_precise_contexts,
            &source,
        );
        #[cfg(test)]
        {
            self.analysis.call_work.slots += call.slots.get();
        }
        let next = link.child();
        if let Some(admission) = admission {
            #[cfg(test)]
            {
                self.analysis.call_work.decisions += 1;
            }
            self.install(ctx, callee, admission)?;
        }
        Ok(Transition { previous, next })
    }
}

pub(super) struct Transition {
    pub(super) previous: Option<usize>,
    pub(super) next: Option<usize>,
}

pub(super) struct Caller<'a> {
    pub(super) solver: &'a mut Solver,
    pub(super) operation: &'a Operation,
    pub(super) site: (usize, usize),
}

impl binding::Links for Caller<'_> {
    fn retire(&mut self, child: usize) {
        self.solver.analysis.states[child]
            .callers
            .remove(&self.site);
    }

    fn listen(&mut self, child: usize) {
        self.solver.analysis.states[child].callers.insert(self.site);
    }

    fn submit(&mut self, child: usize, position: usize) {
        let value = self.operation.get_result(position);
        let incoming = self.solver.analysis.states[self.site.0].usage(value);
        self.solver.require_result(child, position, incoming);
    }

    fn revisit(&mut self, position: usize) {
        self.solver
            .work
            .insert(Work::Argument(self.site.0, self.site.1, position));
    }
}
