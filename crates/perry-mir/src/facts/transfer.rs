use super::{
    Constraint, Demand, Fact, Integer, Interval, MirInteger, Outcomes, Presence, Range,
    Representation, ResultDomain, Solver, ValueFacts, Width, Work, arithmetic_range,
    comparison_domain, declared, guards::orders, integral,
};
use crate::{
    BinaryKind,
    attrs::Integral,
    control::CondBrOp,
    intrinsics::{BuiltinContract, Intrinsic},
    join::Monotone,
    scalar::NumericCastOp,
    semantics::{OperationKind, Projection},
    types::PromiseType,
};
use pliron::{
    builtin::types::IntegerType,
    context::{Context, Ptr},
    identifier::Identifier,
    operation::Operation,
    result::Result,
    r#type::Typed,
    value::Value,
};

/// Arithmetic may wrap only when every consumer explicitly truncates its result.
fn wrapping_domain(ctx: &Context, result: Value) -> Option<Integer> {
    let mut domain: Option<Integer> = None;
    for usage in result.uses(ctx).iter() {
        let user = usage.user_op();
        Operation::get_op::<NumericCastOp>(user, ctx)?;
        let integer = Integer::from_type(ctx, user.deref(ctx).get_result(0).get_type(ctx))?;
        domain = domain.join(Some(integer));
    }
    domain
}

/// Constant operands can use scalar arithmetic when both inputs and the result fit.
fn constant_bigint_domain(ctx: &Context, kind: BinaryKind, inputs: [Value; 2]) -> Option<Integer> {
    let [Some(a), Some(b)] =
        inputs.map(|value| integral(ctx, value.defining_op()?).map(Integral::interval))
    else {
        return None;
    };
    let range = match kind {
        BinaryKind::Div | BinaryKind::Rem => {
            let value = if kind == BinaryKind::Div {
                a.lower.checked_div(b.lower)?
            } else {
                a.lower.checked_rem(b.lower)?
            };
            Interval::point(value)
        }
        _ => match arithmetic_range(kind, Range::Bounds(a), Range::Bounds(b)) {
            Range::Bounds(range) => range,
            _ => return None,
        },
    };
    [Integer::I64, Integer::U64]
        .into_iter()
        .find(|&domain| a.join(b).join(range).is_subset_of(domain.limits()))
}

fn magnitude(i: Interval) -> Option<Interval> {
    let a = i.lower.checked_abs()?;
    let b = i.upper.checked_abs()?;
    Some(Interval {
        lower: if i.lower <= 0 && i.upper >= 0 {
            0
        } else {
            a.min(b)
        },
        upper: a.max(b),
    })
}

impl Solver {
    fn fail(&mut self, ctx: &Context, id: usize, op: Ptr<Operation>, escapes: bool) {
        let current = self.analysis.states[id].summary.effects.failure;
        let body = self.analysis.body(id);
        let failure = current.raised(ctx, &body.function, op, escapes);
        if failure != current {
            self.analysis.states[id].summary.effects.failure = failure;
            self.notify_callers(id);
        }
    }

    pub(super) fn argument(
        &mut self,
        ctx: &Context,
        id: usize,
        index: usize,
        position: usize,
    ) -> Result<()> {
        let Constraint::Op {
            op,
            kind: OperationKind::Call { .. },
            target: Some(target),
            has_aggregate,
            has_promise_operand,
        } = self.analysis.body(id).constraints[index]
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
        let parameter = body.parameters[position];
        let fixed = declared(body.declared_args(), position);
        self.update(
            child,
            parameter,
            self.analysis.states[id].value(input).parameter(),
        );
        if has_aggregate {
            self.heap_alias(
                ctx,
                id,
                input,
                child,
                parameter,
                Work::Argument(id, index, position),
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

    pub(super) fn update(&mut self, id: usize, value: Value, incoming: ValueFacts) {
        let entry = self.analysis.states[id].values.entry(value).or_default();
        let before = *entry;
        let (changed, widened) = entry.update(incoming, self.analysis.keys[id].specialize);
        self.analysis.range_widenings += usize::from(widened);
        if changed {
            let after = *entry;
            self.changed(id, value, (before, after));
        }
    }

    fn call_results(
        &mut self,
        ctx: &Context,
        id: usize,
        child: usize,
        op: Ptr<Operation>,
        asynchronous: bool,
    ) {
        for (position, result) in op.deref(ctx).results().enumerate() {
            let mut facts = self.analysis.states[child].results[position].facts;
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

    pub(super) fn require_result(&mut self, child: usize, position: usize, incoming: Demand) {
        let body = &self.analysis.bodies[self.analysis.keys[child].body];
        self.work.request(
            child,
            position,
            body.declared_results(),
            &mut self.analysis.states[child].results[position].demand,
            incoming,
        );
    }

    fn guarded_arithmetic_ranges(
        &self,
        ctx: &Context,
        id: usize,
        op: Ptr<Operation>,
        inputs: [Value; 2],
    ) -> [Range; 2] {
        let mut ranges = inputs.map(|input| self.analysis.states[id].range(input));
        let Some(origin) = op.deref(ctx).get_parent_block() else {
            return ranges;
        };
        let mut block = origin;
        let order = loop {
            if block.num_preds(ctx) != 1 {
                return ranges;
            }
            let predecessor = block.get_pred(ctx, 0);
            let Some(terminator) = predecessor.deref(ctx).get_terminator(ctx) else {
                return ranges;
            };
            let operation = terminator.deref(ctx);
            if let Some(branch) = Operation::get_op::<CondBrOp>(terminator, ctx) {
                let Some(order) = orders(ctx, &branch)
                    .into_iter()
                    .flatten()
                    .find(|order| order.target == block)
                else {
                    return ranges;
                };
                break order;
            }
            if operation.get_num_successors() != 1 || predecessor == origin {
                return ranges;
            }
            block = predecessor;
        };
        for (input, range) in inputs.into_iter().zip(&mut ranges) {
            if !matches!(range, Range::Bounds(_)) {
                continue;
            }
            let bound = if input == order.smaller {
                order.larger
            } else if input == order.larger {
                order.smaller
            } else {
                continue;
            };
            let Some(bound) = bound
                .defining_op()
                .and_then(|op| integral(ctx, op))
                .map(Integral::interval)
            else {
                continue;
            };
            *range = order.constrain(input, *range, bound);
        }
        ranges
    }

    /// Compute the fact and range of integer arithmetic `result` of `inputs`, whose operand
    /// `ranges` combine according to `kind`. A literal remains non-negative while its range stays non-negative.
    fn arithmetic_result(
        &mut self,
        ctx: &Context,
        id: usize,
        kind: BinaryKind,
        inputs: &[Value],
        ranges: [Range; 2],
        result: Value,
    ) -> ValueFacts {
        let mut fact = self.arithmetic(ctx, id, inputs.iter().copied(), result);
        let [lhs, rhs] = ranges;
        let exact = if !result.get_type(ctx).deref(ctx).is::<IntegerType>()
            && let Some(integer) = fact.integer()
        {
            let state = &self.analysis.states[id];
            let (span, register) = super::precision::decide(
                kind,
                state.usage(result),
                ranges,
                integer,
                state.fact(result),
                inputs.iter().any(|&v| state.value(v).expanded),
            );
            fact = register.map_or(Fact::Original, Fact::Integer);
            if register.is_none() {
                self.require(id, result, Demand::Original);
            }
            span
        } else {
            arithmetic_range(kind, lhs, rhs)
        };
        let range = if matches!(fact, Fact::Original) && !exact.fits_exact_number() {
            Range::Unknown
        } else {
            exact.clamp(fact.integer())
        };
        ValueFacts::numeric(fact, range)
    }

    /// Compute the fact and range of the result of `op` for a service with a numeric `contract`.
    /// Returns `None` for predicates whose boolean results are ordinary values.
    fn contract_result(
        &mut self,
        ctx: &Context,
        id: usize,
        op: Ptr<Operation>,
        intrinsic: Intrinsic,
        contract: BuiltinContract,
    ) -> Option<(Fact, Range)> {
        let operation = op.deref(ctx);
        let result = operation.get_result(0);
        let inputs = operation.operands();
        let range = |solver: &Self, input: Value| solver.analysis.states[id].range(input);
        Some(match contract {
            BuiltinContract::Round => {
                let input = operation.get_operand(0);
                let state = &self.analysis.states[id];
                let fact = match (state.fact(input), state.width(result)) {
                    (Fact::Integer(integer), _) | (_, Some(integer)) => Fact::Integer(integer),
                    (Fact::Numeric, None) if self.analysis.keys[id].specialize => Fact::Numeric,
                    _ => Fact::Original,
                };
                let range = match range(self, input) {
                    Range::Unknown => Range::of(fact.integer()),
                    known => known,
                };
                (fact, range)
            }
            BuiltinContract::Abs | BuiltinContract::Min | BuiltinContract::Max => {
                let required = self.analysis.states[id].usage(result).requirement();
                for input in inputs.clone() {
                    self.require(id, input, Demand::Observed(required));
                }
                let mut fact = self.arithmetic(ctx, id, inputs.clone(), result);
                if matches!(self.analysis.states[id].usage(result), Demand::Observed(_))
                    && fact.integer().is_some_and(|integer| integer.bits() <= 32)
                {
                    fact = Fact::Original;
                }
                let choose = |a: i128, b: i128| {
                    if contract == BuiltinContract::Max {
                        a.max(b)
                    } else {
                        a.min(b)
                    }
                };
                let range = inputs
                    .map(|input| range(self, input))
                    .reduce(|a, b| match (a, b) {
                        (Range::Bottom, _) | (_, Range::Bottom) => Range::Bottom,
                        (Range::Bounds(a), Range::Bounds(b)) => Range::Bounds(Interval {
                            lower: choose(a.lower, b.lower),
                            upper: choose(a.upper, b.upper),
                        }),
                        _ => Range::Unknown,
                    })
                    .unwrap_or(Range::Unknown);
                let range = match range {
                    Range::Bounds(i) if contract == BuiltinContract::Abs => {
                        magnitude(i).map_or(Range::Unknown, Range::Bounds)
                    }
                    r => r,
                };
                (fact, range.clamp(fact.integer()))
            }
            BuiltinContract::UnsignedCount
            | BuiltinContract::ByteValue
            | BuiltinContract::Signed32 => {
                if intrinsic.int32_operands() {
                    // Only the low 32 bits of each operand reach the result.
                    for input in inputs {
                        let unsigned = self.analysis.states[id]
                            .fact(input)
                            .integer()
                            .is_some_and(|integer| !integer.signed());
                        let required = if unsigned { Integer::U32 } else { Integer::I32 };
                        self.require(id, input, Demand::Truncated(Width::Fixed(required)));
                    }
                }
                let integer = match contract {
                    BuiltinContract::ByteValue => Integer::U8,
                    BuiltinContract::Signed32 => Integer::I32,
                    _ => Integer::U32,
                };
                (Fact::Integer(integer), Range::of(Some(integer)))
            }
            BuiltinContract::Predicate => return None,
            BuiltinContract::NumberOnly => {
                let numeric = if self.analysis.keys[id].specialize {
                    Fact::Numeric
                } else {
                    Fact::Original
                };
                if intrinsic != Intrinsic::ParseInt {
                    (Fact::Original, Range::Unknown)
                } else if let Some(parsed) = crate::literals::const_parsed_int(ctx, op) {
                    match parsed.integer() {
                        Some(value) => {
                            let fact = if value as f64 as i128 == value {
                                Fact::Literal
                            } else {
                                numeric
                            };
                            (fact, Range::Bounds(Interval::point(value)))
                        }
                        None => (Fact::Original, Range::Unknown),
                    }
                } else {
                    (numeric, Range::Unknown)
                }
            }
        })
    }

    fn flow(&mut self, id: usize, result: Value, input: Value) {
        self.require(id, input, self.analysis.states[id].usage(result));
    }

    pub(super) fn process(&mut self, ctx: &Context, id: usize, index: usize) -> Result<()> {
        let body = self.analysis.body(id);
        let (op, kind, target, has_aggregate, has_promise_operand) = match body.constraints[index] {
            Constraint::Edge {
                from,
                to,
                promise,
                aggregate,
            } => {
                if aggregate {
                    self.heap_alias(ctx, id, from, id, to, Work::Operation(id, index))?;
                }
                // Promises cannot cast their payload. The target's demand flows back to each input.
                if promise {
                    let state = &self.analysis.states[id];
                    let (a, b) = (state.fact(from), state.fact(to));
                    if a == Fact::Original
                        || b == Fact::Original
                        || (a != Fact::Bottom
                            && b != Fact::Bottom
                            && (a == Fact::Numeric) != (b == Fact::Numeric))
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
        if kind == OperationKind::Intrinsic(Intrinsic::ModuleInitialize)
            && let Some(root) = self
                .analysis
                .generic_context(&Identifier::new(crate::INITIALIZER))
            && self.analysis.states[root].results.len() == 1
        {
            self.analysis.states[root].callers.insert((id, index));
            self.call_results(ctx, id, root, op, true);
            return Ok(());
        }
        if let (OperationKind::Call { asynchronous }, Some(target)) = (kind, target) {
            let generic = self.analysis.generic[target];
            let first = self.analysis.states[generic].callers.insert((id, index));
            if !asynchronous
                && let crate::effects::Failure::Throws { escapes } =
                    self.analysis.states[generic].summary.effects.failure
            {
                self.fail(ctx, id, op, escapes);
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
                    self.work.insert(Work::Argument(id, index, position));
                }
            }
            if first && has_aggregate && next.is_none() {
                self.work.wait(id, index);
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
            self.fail(ctx, id, op, true);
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
            && !matches!(kind, OperationKind::Intrinsic(intrinsic) if intrinsic.int32_operands())
        {
            for input in operation.operands() {
                self.require(id, input, Demand::Observed(None));
            }
        }
        if kind == OperationKind::Return {
            let mut changed = false;
            for (position, value) in operation.operands().enumerate() {
                let key = &self.analysis.keys[id];
                let body = &self.analysis.bodies[key.body];
                let declared = declared(body.declared_results(), position).filter(|_| {
                    !value
                        .get_type(ctx)
                        .deref(ctx)
                        .is::<crate::types::BigIntType>()
                });
                let required = key.signature.results[position];
                let (incoming, demand) = required.return_value(
                    self.analysis.states[id].value(value),
                    declared,
                    body.external,
                );
                self.require(id, value, demand);
                let specialize =
                    self.analysis.keys[id].specialize && required != ResultDomain::Original;
                let (updated, widened) = self.analysis.states[id].results[position]
                    .facts
                    .join(incoming, Representation::Value { specialize });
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
                    Presence::test(crate::Absence::matching(marker, false), true)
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
        id: usize,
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
            // An absent operand can yield NaN even when every present value is an integer.
            let input = operation.get_operand(0);
            let value = self.analysis.states[id].value(input);
            let domain = value.joined_domain(ValueFacts::numeric(Fact::Original, Range::Unknown));
            return ValueFacts::numeric(domain, Range::Unknown);
        }
        if let Some((kind, bigint)) = kind.integer_arithmetic() {
            let (lhs, rhs) = (operation.get_operand(0), operation.get_operand(1));
            if bigint {
                // A WIT input bounds its value, not the result of arbitrary-precision arithmetic.
                let domain = self.analysis.keys[id]
                    .specialize
                    .then(|| {
                        constant_bigint_domain(ctx, kind, [lhs, rhs]).or_else(|| {
                            kind.is_ring_operation()
                                .then(|| wrapping_domain(ctx, result))
                                .flatten()
                        })
                    })
                    .flatten();
                return ValueFacts::numeric(
                    domain.map_or(Fact::Original, Fact::Integer),
                    Range::of(domain),
                );
            }
            let width = self.analysis.states[id].usage(result).requirement();
            for input in [lhs, rhs] {
                self.require(id, input, Demand::Observed(width));
            }
            let ranges = self.guarded_arithmetic_ranges(ctx, id, op, [lhs, rhs]);
            return self.arithmetic_result(ctx, id, kind, &[lhs, rhs], ranges, result);
        }
        if matches!(
            kind,
            OperationKind::Binary {
                op: BinaryKind::Rem,
                ..
            }
        ) {
            let lhs = operation.get_operand(0);
            let rhs = operation.get_operand(1);
            let fact = if self.analysis.keys[id].specialize
                && (self.analysis.states[id].fact(lhs).needs_lossless_64()
                    || self.analysis.states[id].fact(rhs).needs_lossless_64())
            {
                Fact::Numeric
            } else {
                Fact::Original
            };
            let range = arithmetic_range(
                BinaryKind::Rem,
                self.analysis.states[id].range(lhs),
                self.analysis.states[id].range(rhs),
            );
            return ValueFacts::numeric(fact, range);
        }
        if kind == OperationKind::Intrinsic(Intrinsic::BigIntNegate) {
            let domain = self.analysis.keys[id]
                .specialize
                .then(|| wrapping_domain(ctx, result))
                .flatten();
            return ValueFacts::numeric(
                domain.map_or(Fact::Original, Fact::Integer),
                Range::of(domain),
            );
        }
        if let OperationKind::Intrinsic(intrinsic) = kind
            && let Some(contract) = intrinsic.policy().numeric
            && let Some((fact, range)) = self.contract_result(ctx, id, op, intrinsic, contract)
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
            if let Some(integer) = Integer::from_type(ctx, operand.get_type(ctx)) {
                return ValueFacts::numeric(
                    Fact::Integer(integer),
                    self.analysis.states[id].range(operand),
                );
            }
        }
        let outcome = match kind {
            OperationKind::Rejected => Outcomes::REJECTED,
            OperationKind::Combine(_) => heap_facts
                .unwrap_or_default()
                .outcome
                .join(Outcomes::PENDING),
            _ => heap_facts.map_or_else(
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
        } else if let Some(facts) = heap_facts {
            facts.domain
        } else {
            Fact::Original
        };
        let range = if let Some(facts) = heap_facts {
            facts.range
        } else if let Some(value) = number {
            Range::Bounds(value.interval()).clamp(fact.integer())
        } else if matches!(
            kind,
            OperationKind::ArrayLength | OperationKind::StringLength
        ) || kind == OperationKind::Intrinsic(Intrinsic::BytesLength)
        {
            Range::of(Some(Integer::U32))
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
    pub(super) fn deliver_demand(&mut self, id: usize, position: usize) {
        let returns = self.analysis.body(id).returns.clone();
        if let Some(sites) = returns.get(position) {
            let demand = self.analysis.states[id].results[position].demand;
            for &value in sites.iter() {
                #[cfg(test)]
                {
                    self.analysis.call_work.returns += 1;
                }
                self.require(id, value, demand);
            }
        }
    }

    fn require(&mut self, id: usize, value: Value, demand: Demand) {
        if demand == Demand::None {
            return;
        }
        let entry = self.analysis.states[id].values.entry(value).or_default();
        let before = *entry;
        if entry.demand.advance(demand) {
            let after = *entry;
            self.changed(id, value, (before, after));
        }
    }
}

impl OperationKind {
    fn promise_input(self) -> Option<(usize, bool)> {
        match self {
            Self::Await | Self::PromiseValue => Some((0, true)),
            other => Some((other.promise_payload()?, false)),
        }
    }

    pub(super) fn reads_demand(self) -> bool {
        use BuiltinContract::{Abs, Max, Min, Round};
        self.promise_input().is_some()
            || matches!(self.integer_arithmetic(), Some((_, false)))
            || matches!(self, Self::Call { .. })
            || matches!(self, Self::Intrinsic(i)
                if matches!(i.policy().numeric, Some(Round | Min | Max | Abs)))
    }
}

impl Solver {
    fn arithmetic(
        &self,
        ctx: &Context,
        id: usize,
        inputs: impl Iterator<Item = Value>,
        result: Value,
    ) -> Fact {
        if let Some(integer) = Integer::from_type(ctx, result.get_type(ctx)) {
            return Fact::Integer(integer);
        }
        let state = &self.analysis.states[id];
        if state.preserves_original(result) {
            return Fact::Original;
        }
        let (mut has_numeric, mut has_original, mut wide, mut negative) =
            (false, false, false, false);
        let mut common_int: Option<Integer> = None;
        for v in inputs {
            let fact = state.fact(v);
            negative |= !matches!(state.range(v), Range::Bounds(i) if i.lower >= 0);
            match fact {
                Fact::Bottom => return Fact::Bottom,
                Fact::Numeric => has_numeric = true,
                Fact::Original => has_original = true,
                Fact::Integer(int) => {
                    wide |= fact.needs_lossless_64();
                    common_int = common_int.join(Some(int));
                }
                Fact::Literal => {}
            }
        }
        let specialize = self.analysis.keys[id].specialize;
        if specialize && (has_numeric || (has_original && wide)) {
            return Fact::Numeric;
        }
        if has_original {
            return Fact::Original;
        }
        if !specialize {
            return if !has_numeric && common_int.is_none() {
                Fact::Literal
            } else {
                Fact::Original
            };
        }
        if common_int.is_some() && negative && state.is_constrained(result) {
            common_int = common_int.join(Some(Integer::I32));
        }
        common_int
            .join(state.width(result))
            .map_or(Fact::Literal, Fact::Integer)
    }
}
