use super::{
    ArgumentDomain, Constraint, ContextId, Demand, Fact, Integer, Interval, MirInteger,
    ObservedBits, Operand, Operator, Outcomes, Precision, Presence, Range, Representation, Solver,
    ValueFacts, Width, Work, arithmetic_range, comparison_domain, declared, integral, precision,
};
use crate::{
    attrs::{BinaryKind, Integral},
    contracts::{OperationKind, Projection},
    control::CondBrOp,
    diagnostics::internal,
    effects::Failure,
    intrinsics::{BuiltinContract, Intrinsic},
    join::Monotone,
    types::PromiseType,
};
use pliron::{
    builtin::types::IntegerType,
    context::{Context, Ptr},
    operation::Operation,
    result::Result,
    r#type::Typed,
    value::Value,
};

impl Solver {
    fn fail(&mut self, ctx: &Context, id: ContextId, op: Ptr<Operation>, thrown: Failure) {
        let current = self.analysis.states[id].summary.effects.failure;
        let body = self.analysis.body(id);
        let failure = current.raised(ctx, &body.function, op, thrown);
        if failure != current {
            self.analysis.states[id].summary.effects.failure = failure;
            self.notify_callers(id);
        }
    }

    pub(super) fn argument(
        &mut self,
        ctx: &Context,
        id: ContextId,
        index: usize,
        position: usize,
    ) -> Result<()> {
        let Constraint::Op {
            op,
            kind: OperationKind::Call { .. },
            target: Some(target),
            has_aggregate,
            has_promise_operand,
        } = self.analysis.body(id).constraint(index)
        else {
            return Ok(());
        };
        let generic = self.analysis.generic[target];
        let operation = op.deref(ctx);
        let input = operation.get_operand(position);
        #[cfg(test)]
        {
            self.analysis.call_work.arguments += 1;
        }
        if has_promise_operand && input.get_type(ctx).deref(ctx).is::<PromiseType>() {
            self.require(id, input, Demand::Original);
        }
        let specialized = self.analysis.keys[id].specialize;
        let child = if specialized {
            let Some(child) = self.analysis.states[id].child(op) else {
                return Ok(());
            };
            child
        } else {
            generic
        };
        let body = self.analysis.body(child);
        let domains = &self.analysis.keys[child].signature.args;
        let parameter = body.parameters.get_index(position);
        let Some((&parameter, &domain)) = parameter.zip(domains.get(position)) else {
            return Err(internal("a call passes more arguments than its callee has"));
        };
        let fixed = declared(body.declared_args(), position);
        let mut supplied = self.analysis.states[id].value(input);
        if let ArgumentDomain::Integer(integer) = domain {
            supplied.range = supplied.domain.cast_range(supplied.range, integer);
        }
        self.update(child, parameter, supplied.parameter());
        if has_aggregate {
            self.heap_alias(
                ctx,
                id,
                input,
                child,
                parameter,
                Work::Argument(id.0, index, position),
            )?;
        }
        if specialized {
            let demand = match fixed {
                Some(integer) => Demand::Truncated(Width::Fixed(integer)),
                None => self.analysis.states[child].usage(parameter),
            };
            self.require(id, input, demand);
        }
        Ok(())
    }

    pub(super) fn update(&mut self, id: ContextId, value: Value, incoming: ValueFacts) {
        let entry = self.analysis.states[id].values.entry(value).or_default();
        let before = *entry;
        let representation = if value.defining_op().is_some() {
            Representation::Computed
        } else {
            Representation::Merged
        };
        let (changed, widened) = entry.update(incoming, representation);
        self.analysis.range_widenings += usize::from(widened);
        if changed {
            let after = *entry;
            self.changed(id, value, (before, after));
        }
    }

    fn call_results(
        &mut self,
        ctx: &Context,
        id: ContextId,
        child: ContextId,
        op: Ptr<Operation>,
        asynchronous: bool,
    ) {
        for (position, result) in op.deref(ctx).results().enumerate() {
            let mut facts = self.analysis.states[child].result(position).facts;
            let outcome = if asynchronous {
                if self.analysis.states[child]
                    .summary
                    .effects
                    .failure
                    .escapes()
                {
                    Outcomes::ANY
                } else {
                    Outcomes::PENDING.join(Outcomes::FULFILLED)
                }
            } else {
                facts.outcome
            };
            facts.outcome = outcome;
            self.update(id, result, facts);
        }
    }

    pub(super) fn require_result(&mut self, child: ContextId, position: usize, incoming: Demand) {
        let body = &self.analysis.bodies[self.analysis.keys[child].body];
        self.work.request(
            child.0,
            position,
            body.declared_results(),
            &mut self.analysis.states[child].result(position).demand,
            incoming,
        );
    }

    /// Compute the fact and range of integer arithmetic `result` of `inputs`, whose operand
    /// `ranges` combine according to `kind`. A literal remains non-negative while its range stays non-negative.
    fn arithmetic_result(
        &mut self,
        ctx: &Context,
        id: ContextId,
        kind: BinaryKind,
        inputs: &[Value],
        ranges: [Range; 2],
        result: Value,
    ) -> ValueFacts {
        let mut fact = self.arithmetic(ctx, id, inputs.iter().copied(), result);
        let [lhs, rhs] = ranges;
        let precision = precision(ctx, result);
        let range = arithmetic_range(kind, lhs, rhs, precision);
        if fact == Fact::Literal
            && precision == Precision::Double
            && kind.operator().may_return_negative_zero(lhs, rhs)
        {
            self.require(id, result, Demand::Original);
            fact = Fact::Original;
        }
        if !result.get_type(ctx).deref(ctx).is::<IntegerType>()
            && let Some(integer) = fact.integer()
        {
            let observed = match self.analysis.states[id].usage(result) {
                Demand::Observed(_) => ObservedBits::All,
                Demand::Truncated(_) => ObservedBits::Low,
                Demand::None | Demand::Original => {
                    return ValueFacts::numeric(Fact::Literal, range);
                }
            };
            let register = kind
                .operator()
                .register(lhs, rhs, integer, precision, observed);
            fact = register.map_or(Fact::Original, Fact::Integer);
            if register.is_none() {
                self.require(id, result, Demand::Original);
            }
        }
        ValueFacts::numeric(fact, range.clamp(fact.integer()))
    }

    /// Compute the fact and range of the result of `op` for a service with a numeric `contract`.
    /// Returns `None` for predicates whose boolean results are ordinary values.
    fn contract_result(
        &mut self,
        ctx: &Context,
        id: ContextId,
        op: Ptr<Operation>,
        contract: BuiltinContract,
    ) -> Option<(Fact, Range)> {
        let operation = op.deref(ctx);
        let result = operation.get_result(0);
        let inputs = operation.operands();
        let range = |solver: &Self, input: Value| solver.analysis.states[id].range(input);
        Some(match contract {
            BuiltinContract::IntegerIdentity => {
                let input = operation.get_operand(0);
                let required = self.analysis.states[id].usage(result).requirement();
                self.require(id, input, Demand::Observed(required));
                let value = self.analysis.states[id].value(input);
                let rounds = [input, result].map(|value| precision(ctx, value))
                    == [Precision::Exact, Precision::Double];
                if !rounds || value.range.fits_exact_number() {
                    (value.domain, value.range)
                } else {
                    (Fact::Original, Range::Unknown)
                }
            }
            BuiltinContract::Abs | BuiltinContract::Min | BuiltinContract::Max => {
                let required = self.analysis.states[id].usage(result).requirement();
                for input in inputs.clone() {
                    self.require(id, input, Demand::Observed(required));
                }
                let zero = Range::Bounds(Interval::point(0));
                let first = range(self, operation.get_operand(0));
                let range = if contract == BuiltinContract::Abs {
                    let negated = zero.combine(Operator::Sub, first, Precision::Exact);
                    first.extreme(negated, true).extreme(zero, true)
                } else {
                    let second = range(self, operation.get_operand(1));
                    first.extreme(second, contract == BuiltinContract::Max)
                };
                let mut fact = self.arithmetic(ctx, id, inputs.clone(), result);
                if !result.get_type(ctx).deref(ctx).is::<IntegerType>()
                    && let Some(integer) = fact.integer()
                {
                    let held = inputs.fold(range, |held, input| {
                        held.join(self.analysis.states[id].range(input))
                    });
                    fact = held.register(integer).map_or(Fact::Original, Fact::Integer);
                }
                (fact, range.clamp(fact.integer()))
            }
            BuiltinContract::ByteLength => (
                Fact::Integer(Integer::U32),
                Range::Bounds(crate::byte_lengths()),
            ),
            BuiltinContract::ByteValue => {
                (Fact::Integer(Integer::U8), Range::of(Some(Integer::U8)))
            }
            BuiltinContract::Predicate => return None,
            BuiltinContract::NumberOnly => match integral(ctx, op) {
                Some(Integral::Literal(value)) => {
                    (Fact::Literal, Range::Bounds(Interval::point(value)))
                }
                _ => (Fact::Original, Range::Unknown),
            },
        })
    }

    fn require_bits(
        &mut self,
        id: ContextId,
        operator: Operator,
        inputs: [Value; 2],
        usage: Demand,
    ) {
        let observed = match usage {
            Demand::None => return,
            Demand::Truncated(_) => usage.register(),
            Demand::Observed(_) | Demand::Original => None,
        };
        let [lhs, rhs] = inputs;
        let ranges = inputs.map(|input| self.analysis.states[id].range(input));
        let [left, right] = ranges;
        if ranges.contains(&Range::Bottom) {
            return;
        }
        let operands = [
            (lhs, Operand::Left, left, right),
            (rhs, Operand::Right, right, left),
        ];
        for (input, operand, range, other) in operands {
            let demand = match operator.read_bits(operand, other, observed) {
                Some(bits) => Demand::Truncated(Width::Fixed(bits)),
                None => {
                    let register = range
                        .interval()
                        .and_then(|held| held.register(Integer::I64));
                    let register = register.unwrap_or(Integer::I64);
                    Demand::Observed(Some(Width::Fixed(register)))
                }
            };
            self.require(id, input, demand);
        }
    }

    fn word_result(
        &mut self,
        id: ContextId,
        inputs: impl Iterator<Item = Value>,
        operator: Operator,
        word: Integer,
    ) -> ValueFacts {
        let mut ranges = [Range::point(-1); 2];
        for (input, range) in inputs.zip(&mut ranges) {
            let state = &self.analysis.states[id];
            *range = state.range(input);
            let unsigned = matches!(state.fact(input).integer(), Some(i) if !i.signed());
            let required = if unsigned { Integer::U32 } else { Integer::I32 };
            self.require(id, input, Demand::Truncated(Width::Fixed(required)));
        }
        let [lhs, rhs] = ranges;
        ValueFacts::numeric(Fact::Integer(word), lhs.combine_words(operator, rhs, word))
    }

    fn flow(&mut self, id: ContextId, result: Value, input: Value) {
        self.require(id, input, self.analysis.states[id].usage(result));
    }

    pub(super) fn process(&mut self, ctx: &Context, id: ContextId, index: usize) -> Result<()> {
        let body = self.analysis.body(id);
        let (op, kind, target, has_aggregate, has_promise_operand) = match body.constraint(index) {
            Constraint::Edge {
                from,
                to,
                promise,
                aggregate,
            } => {
                if aggregate {
                    self.heap_alias(ctx, id, from, id, to, Work::Operation(id.0, index))?;
                }
                // Promises cannot cast their payload. The target's demand flows back to each input.
                if promise {
                    let state = &self.analysis.states[id];
                    let (a, b) = (state.fact(from), state.fact(to));
                    if a == Fact::Original
                        || b == Fact::Original
                        || a.integer().zip(b.integer()).is_some_and(|(x, y)| x != y)
                    {
                        self.require(id, to, Demand::Original);
                    }
                }
                self.flow(id, to, from);
                self.update(id, to, self.analysis.states[id].value(from));
                return Ok(());
            }
            Constraint::Op {
                op,
                kind,
                target,
                has_aggregate,
                has_promise_operand,
            } => (op, kind, target, has_aggregate, has_promise_operand),
        };
        if let (OperationKind::Call { asynchronous }, Some(target)) = (kind, target) {
            let generic = self.analysis.generic[target];
            let first = self.analysis.states[generic].callers.insert((id, index));
            let effects = self.analysis.states[generic].summary.effects;
            match effects.failure {
                Failure::Throws { .. } if !asynchronous => self.fail(ctx, id, op, effects.failure),
                _ if asynchronous && effects.exits => {
                    self.fail(ctx, id, op, Failure::Throws { escapes: false });
                }
                _ => {}
            }
            let operation = op.deref(ctx);
            let mut revisit = first;
            let next = if self.analysis.keys[id].specialize {
                let previous = self.analysis.states[id].child(op);
                let next = self.select_call(ctx, id, op, target, asynchronous)?;
                if let Some(child) = next
                    && next != previous
                {
                    if let Some(old) = previous {
                        self.analysis.states[old].callers.remove(&(id, index));
                    }
                    self.analysis.states[child].callers.insert((id, index));
                    for (i, value) in operation.results().enumerate() {
                        self.require_result(child, i, self.analysis.states[id].usage(value));
                    }
                    revisit = true;
                }
                next
            } else {
                Some(generic)
            };
            if revisit {
                for position in 0..operation.get_num_operands() {
                    self.work.insert(Work::Argument(id.0, index, position));
                }
            }
            if first && has_aggregate && next.is_none() {
                self.work.insert(Work::Unreached(id.0, index));
            }
            if let Some(child) = next {
                if has_aggregate {
                    self.heap_call_results(ctx, id, index, child, op)?;
                }
                self.call_results(ctx, id, child, op, asynchronous);
            }
            return Ok(());
        }
        let operation = op.deref(ctx);
        if kind == OperationKind::Await
            && self.analysis.states[id]
                .outcome(operation.get_operand(0))
                .may_reject()
        {
            self.fail(ctx, id, op, Failure::Throws { escapes: true });
        }
        if has_promise_operand
            && !matches!(kind, OperationKind::Await | OperationKind::PromiseValue)
            && kind != OperationKind::Branch
        {
            for value in operation.operands() {
                if value.get_type(ctx).deref(ctx).is::<PromiseType>() {
                    self.require(id, value, Demand::Original);
                }
            }
        }
        let heap_facts = self.heap_operation(ctx, id, index, op, kind, has_aggregate)?;
        if kind == OperationKind::Branch {
            if Operation::is_op::<crate::BrOp>(op, ctx) {
                // Every operand of an unconditional branch is forwarded.
            } else if crate::is_any::<(CondBrOp, crate::BrTableOp)>(ctx, op) {
                self.require(id, operation.get_operand(0), Demand::Observed(None));
            } else {
                for (position, input) in operation.operands().enumerate() {
                    if pliron_control::forwarded_operand(ctx, op, position).is_none() {
                        self.require(id, input, Demand::Observed(None));
                    }
                }
            }
        } else if !matches!(
            kind,
            OperationKind::Return
                | OperationKind::Call { .. }
                | OperationKind::NumericCast
                | OperationKind::Await
                | OperationKind::PromiseValue
        ) && kind.integer_arithmetic().is_none()
            && kind.promise_payload().is_none()
            && !matches!(kind, OperationKind::Intrinsic(intrinsic) if intrinsic.word_operator().is_some())
        {
            for (position, input) in operation.operands().enumerate() {
                let indexes = kind.element_index() == Some(position);
                let width = indexes.then_some(Width::Fixed(Integer::I32));
                self.require(id, input, Demand::Observed(width));
            }
        }
        if kind == OperationKind::Return {
            let mut changed = false;
            for (position, value) in operation.operands().enumerate() {
                let key = &self.analysis.keys[id];
                let body = &self.analysis.bodies[key.body];
                let declared = declared(body.declared_results(), position);
                let Some(required) = key.signature.results.get(position) else {
                    return Err(internal("a function returns an undeclared result"));
                };
                let (incoming, demand) = required.return_value(
                    self.analysis.states[id].value(value),
                    declared,
                    super::ports::argument_kind(ctx, value),
                    body.external,
                );
                self.require(id, value, demand);
                let result = self.analysis.states[id].result(position);
                let (updated, widened) =
                    result
                        .facts
                        .merge(incoming, result.demand, Representation::Merged);
                changed |= updated;
                self.analysis.range_widenings += usize::from(widened);
            }
            if changed {
                self.notify_callers(id);
            }
            return Ok(());
        }
        if kind == OperationKind::Compare
            && let Some(domain) = comparison_domain(
                ctx,
                &self.analysis.states[id],
                &[operation.get_operand(0), operation.get_operand(1)],
            )
        {
            for input in operation.operands() {
                if matches!(self.analysis.states[id].fact(input), Fact::Literal) {
                    self.require(id, input, Demand::Observed(Some(Width::Fixed(domain))));
                }
            }
        }
        for result in operation.results() {
            let mut facts = self.result_facts(ctx, id, op, result, kind, heap_facts);
            let input = |i| self.analysis.states[id].value(operation.get_operand(i));
            let declared = || Presence::declared(ctx, result.get_type(ctx));
            facts.regex = match kind {
                OperationKind::Regex(literal) => match literal.shape(ctx) {
                    Ok(shape) => Some(shape),
                    Err(error) => return pliron::input_err_noloc!(error),
                },
                OperationKind::Absent(_) => None,
                OperationKind::Intrinsic(Intrinsic::RegexClone) => input(0).regex,
                OperationKind::Project(Projection::Field(_) | Projection::Element { .. })
                | OperationKind::Combine(crate::Combinator::Race) => {
                    heap_facts.map_or(Some(crate::RegexShape::default()), |facts| facts.regex)
                }
                _ if let Some(i) = kind.aliased_operand() => input(i).regex,
                _ => Some(crate::RegexShape::default()),
            };
            facts.presence = match kind {
                OperationKind::Absent(marker) => {
                    Presence::absent(crate::Absence::matching(marker, false))
                }
                OperationKind::Project(Projection::Wrap) => Presence::PRESENT,
                OperationKind::Project(Projection::Cast) => input(0).presence.intersect(declared()),
                OperationKind::Project(Projection::Field(_)) => {
                    heap_facts.map_or_else(declared, |v| v.presence)
                }
                _ => declared(),
            };
            self.update(id, result, facts);
        }
        Ok(())
    }

    fn result_facts(
        &mut self,
        ctx: &Context,
        id: ContextId,
        op: Ptr<Operation>,
        result: Value,
        kind: OperationKind,
        heap_facts: Option<ValueFacts>,
    ) -> ValueFacts {
        let operation = op.deref(ctx);
        if let Some((index, projection)) = kind.promise_input() {
            let input = operation.get_operand(index);
            let promise = if projection { input } else { result };
            let mut facts = self.analysis.states[id].value(input);
            facts.outcome = match kind {
                OperationKind::Await | OperationKind::PromiseValue => {
                    Outcomes::unknown(ctx, result.get_type(ctx))
                }
                OperationKind::Resolved => Outcomes::FULFILLED,
                _ => Outcomes::ANY,
            };
            if projection && facts.domain == Fact::Original {
                self.require(id, promise, Demand::Original);
            }
            if self.analysis.states[id].preserves_original(promise) {
                if !projection {
                    facts.domain = Fact::Original;
                }
            } else {
                self.flow(id, result, input);
            }
            return facts;
        }
        if kind == OperationKind::Project(Projection::ToNumber) {
            let input = operation.get_operand(0);
            let value = self.analysis.states[id].value(input);
            if value.presence.absent.is_none() {
                return ValueFacts::numeric(value.domain, value.range);
            }
            // An absent operand can yield NaN even when every present value is an integer.
            let domain = value.joined_domain(ValueFacts::numeric(Fact::Original, Range::Unknown));
            return ValueFacts::numeric(domain, Range::Unknown);
        }
        if let Some((kind, bigint)) = kind.integer_arithmetic() {
            let (lhs, rhs) = (operation.get_operand(0), operation.get_operand(1));
            let usage = self.analysis.states[id].usage(result);
            if bigint {
                self.require_bits(id, kind.operator(), [lhs, rhs], usage);
            } else {
                let remainder = kind == BinaryKind::Rem;
                let width = usage.requirement();
                let width = width.or(remainder.then_some(Width::Fixed(Integer::I32)));
                for input in [lhs, rhs] {
                    self.require(id, input, Demand::Observed(width));
                }
            }
            let state = &self.analysis.states[id];
            let orders = self.analysis.body(id).dominating_orders.get(&op);
            let ranges = [lhs, rhs].map(|input| {
                orders
                    .into_iter()
                    .flatten()
                    .fold(state.range(input), |range, order| {
                        order.constrain(input, range, |bound| state.range(bound))
                    })
            });
            return self.arithmetic_result(ctx, id, kind, &[lhs, rhs], ranges, result);
        }
        if let OperationKind::Intrinsic(intrinsic) = kind
            && let Some((operator, word)) = intrinsic.word_operator()
        {
            return self.word_result(id, operation.operands(), operator, word);
        }
        if let OperationKind::Intrinsic(intrinsic) = kind
            && let Some(contract) = intrinsic.policy().numeric
            && let Some((fact, range)) = self.contract_result(ctx, id, op, contract)
        {
            let mut facts = ValueFacts::numeric(fact, range);
            facts.outcome = Outcomes::unknown(ctx, result.get_type(ctx));
            return facts;
        }
        if kind == OperationKind::NumericCast {
            let operand = operation.get_operand(0);
            if let Some(integer) = Integer::from_type(ctx, result.get_type(ctx)) {
                self.require(id, operand, Demand::Truncated(Width::Fixed(integer)));
                let input = self.analysis.states[id].value(operand);
                let range = input.domain.cast_range(input.range, integer);
                return ValueFacts::numeric(Fact::Integer(integer), range);
            }
            let range = self.analysis.states[id].range(operand);
            let ty = operand.get_type(ctx);
            if let Some(integer) = Integer::from_type(ctx, ty) {
                return ValueFacts::numeric(Fact::Integer(integer), range);
            }
            if ty.deref(ctx).is::<IntegerType>() && range != Range::Unknown {
                return ValueFacts::numeric(Fact::Literal, range);
            }
        }
        let known = heap_facts.or_else(|| {
            let index = kind.aliased_operand()?;
            Some(self.analysis.states[id].value(operation.get_operand(index)))
        });
        let outcome = match kind {
            OperationKind::Rejected => Outcomes::REJECTED,
            OperationKind::Combine(_) => known.unwrap_or_default().outcome.join(Outcomes::PENDING),
            _ => known.map_or_else(
                || Outcomes::unknown(ctx, result.get_type(ctx)),
                |facts| facts.outcome,
            ),
        };
        let number = if kind == OperationKind::Unknown {
            integral(ctx, op)
        } else {
            None
        };
        let fact = if matches!(number, Some(Integral::Literal(_))) {
            Fact::Literal
        } else if let Some(integer) = Integer::from_type(ctx, result.get_type(ctx)) {
            Fact::Integer(integer)
        } else if let Some(facts) = known {
            facts.domain
        } else {
            Fact::Original
        };
        let range = if let Some(facts) = known {
            facts.range
        } else if let Some(value) = number {
            Range::Bounds(value.interval()).clamp(fact.integer())
        } else if kind == OperationKind::ArrayLength {
            Range::Bounds(crate::dense_lengths())
        } else if kind == OperationKind::StringLength {
            Range::Bounds(crate::byte_lengths())
        } else if fact.integer().is_some() {
            Range::of(fact.integer())
        } else if kind == OperationKind::NumericCast {
            self.analysis.states[id].range(operation.get_operand(0))
        } else {
            Range::Unknown
        };
        let mut facts = ValueFacts::numeric(fact, range);
        facts.outcome = outcome;
        facts
    }
}

impl Solver {
    pub(super) fn deliver_demand(&mut self, id: ContextId, position: usize) {
        let returns = self.analysis.body(id).returns.clone();
        if let Some(sites) = returns.get(position) {
            let demand = self.analysis.states[id].result(position).demand;
            for &value in sites.iter() {
                #[cfg(test)]
                {
                    self.analysis.call_work.returns += 1;
                }
                self.require(id, value, demand);
            }
        }
    }

    fn require(&mut self, id: ContextId, value: Value, demand: Demand) {
        if demand == Demand::None {
            return;
        }
        let entry = self.analysis.states[id].values.entry(value).or_default();
        let before = *entry;
        if entry.require(demand) {
            let after = *entry;
            self.changed(id, value, (before, after));
        }
    }
}
