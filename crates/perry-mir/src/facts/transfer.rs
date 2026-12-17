use super::{
    Constraint, Demand, Fact, ISet, Integer, Interval, MirInteger, Outcomes, Presence, Range,
    Representation, ResultDomain, Solver, ValueFacts, Width, Work, arithmetic_range, binding,
    comparison_domain, declared,
    guards::orders,
    integer_arithmetic, integral,
    requirements::Returns,
    selection::{Caller, Transition},
};
use crate::{
    attrs::{BinaryKind, Integral},
    control::CondBrOp,
    foreign::Phase,
    intrinsics::{BuiltinContract, Intrinsic},
    join::Monotone,
    scalar::{BinaryOp, CompareOp, NumericCastOp},
    semantics::OperationKind,
    types::PromiseType,
};
use pliron::{
    builtin::{
        op_interfaces::{BranchOpInterface, OneOpdInterface},
        types::IntegerType,
    },
    context::{Context, Ptr},
    op::op_cast,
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
        _ => match arithmetic_range(kind, Range::Bounds(a), Range::Bounds(b), None) {
            Range::Bounds(range) => range,
            _ => return None,
        },
    };
    [Integer::I64, Integer::U64]
        .into_iter()
        .find(|&domain| a.hull(b).hull(range).within(domain.limits()))
}

impl Solver {
    fn operation_effects(
        &mut self,
        ctx: &Context,
        id: usize,
        op: Ptr<Operation>,
        kind: OperationKind,
    ) {
        let operation = op.deref(ctx);
        if kind == OperationKind::Await
            && self.analysis.states[id]
                .outcome(operation.get_operand(0))
                .may_reject()
        {
            let current = self.analysis.states[id].summary.effects.failure;
            let failure = self.analysis.bodies[&self.analysis.keys[id].function]
                .effects
                .fail(current, op, true);
            if failure != current {
                self.analysis.states[id].summary.effects.failure = failure;
                self.notify_callers(id);
            }
        }
        for result in operation
            .results()
            .filter(|value| crate::types::is_reference(ctx, value.get_type(ctx)))
        {
            for input in operation.operands() {
                self.propagate_origins(id, input, result);
            }
        }
        let escaping = match kind {
            OperationKind::Foreign(Phase::Start)
            | OperationKind::Return
            | OperationKind::Raise
            | OperationKind::Call { .. } => 0..operation.get_num_operands(),
            OperationKind::Intrinsic(Intrinsic::ExceptionSetCause)
            | OperationKind::PromiseSettle(_) => 1..2,
            OperationKind::Mutate(mutation) => mutation
                .stored_operand()
                .map_or(0..0, |index| index..index + 1),
            _ => 0..0,
        };
        for index in escaping {
            self.escape(id, operation.get_operand(index));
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
            kind: OperationKind::Call { asynchronous },
        } = self.analysis.bodies[&self.analysis.keys[id].function].constraints[index]
        else {
            return Ok(());
        };
        let Some(generic) =
            crate::calls::callee(ctx, op).and_then(|callee| self.analysis.generic_context(&callee))
        else {
            return Ok(());
        };
        let operation = op.deref(ctx);
        let input = operation.get_operand(position);
        #[cfg(test)]
        {
            self.analysis.call_work.arguments += 1;
        }
        if input.get_type(ctx).deref(ctx).is::<PromiseType>() {
            self.require(id, input, Demand::Original);
        }
        for result in operation
            .results()
            .filter(|value| crate::types::is_reference(ctx, value.get_type(ctx)))
        {
            self.propagate_origins(id, input, result);
        }
        if asynchronous
            || self.analysis.states[generic]
                .summary
                .escapes
                .contains(&position)
        {
            self.escape(id, input);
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
        let body = &self.analysis.bodies[&self.analysis.keys[child].function];
        let parameter = body.parameters[position];
        let fixed = declared(&body.declared_args, position);
        let mut facts = self.analysis.states[id].value(input);
        facts.domain = Fact::Bottom;
        self.update(child, parameter, facts);
        self.heap_alias(
            ctx,
            id,
            input,
            child,
            parameter,
            Work::Argument(id, index, position),
        )?;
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
            self.changed(id, value, Some((before, after)));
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
        let body = &self.analysis.bodies[&self.analysis.keys[child].function];
        self.work.request(
            child,
            position,
            &body.declared_results,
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
        let exact = arithmetic_range(kind, lhs, rhs, None);
        if !result.get_type(ctx).deref(ctx).is::<IntegerType>()
            && let Some(integer) = fact.integer()
            && matches!(self.analysis.states[id].usage(result), Demand::Observed(_))
        {
            let fits_register = exact.fits(integer);
            let may_produce_negative_zero = kind == BinaryKind::Mul
                && matches!((lhs, rhs), (Range::Bounds(a), Range::Bounds(b))
                    if (a.lower < 0 && b.lower <= 0 && b.upper >= 0)
                        || (b.lower < 0 && a.lower <= 0 && a.upper >= 0));
            if may_produce_negative_zero || (!fits_register && !self.analysis.keys[id].specialize) {
                if inputs.iter().any(|&input| {
                    let facts = self.analysis.states[id].value(input);
                    facts.domain == Fact::Numeric
                        || (facts.domain.needs_lossless_64() && !facts.range.fits_exact_number())
                }) {
                    fact = Fact::Numeric;
                } else {
                    self.require(id, result, Demand::Original);
                    fact = Fact::Original;
                }
            } else if !fits_register {
                let widened = exact.interval().and_then(|i| i.include(integer));
                fact = Fact::Integer(widened.unwrap_or_else(|| integer.unconstrained()));
            }
        }
        let range = arithmetic_range(kind, lhs, rhs, fact.integer());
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
                let max = contract == BuiltinContract::Max;
                let range = inputs
                    .map(|input| range(self, input))
                    .reduce(|a, b| match (a, b) {
                        (Range::Bottom, _) | (_, Range::Bottom) => Range::Bottom,
                        (Range::Bounds(a), Range::Bounds(b)) => Range::Bounds(a.extreme(b, max)),
                        _ => Range::Unknown,
                    });
                let range = match range {
                    Some(Range::Bottom) => Range::Bottom,
                    Some(Range::Bounds(interval)) if contract == BuiltinContract::Abs => interval
                        .checked_abs()
                        .map_or(Range::of(fact.integer()), |interval| {
                            Range::clamp(interval, fact.integer())
                        }),
                    Some(Range::Bounds(interval)) => Range::clamp(interval, fact.integer()),
                    None | Some(Range::Unknown) => Range::of(fact.integer()),
                };
                (fact, range)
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
                } else if let Some(parsed) = super::domains::const_parsed_int(ctx, op) {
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
        let constraint = self.analysis.bodies[&self.analysis.keys[id].function].constraints[index];
        let (op, kind) = match constraint {
            Constraint::Edge { from, to } => {
                self.heap_alias(ctx, id, from, id, to, Work::Operation(id, index))?;
                self.propagate_origins(id, from, to);
                // Joined promises share one payload representation, and no cast converts a
                // promise; incompatible payloads keep the declared representation.
                let state = &self.analysis.states[id];
                let (source, target) = (state.fact(from), state.fact(to));
                if from.get_type(ctx).deref(ctx).is::<PromiseType>()
                    && (state.preserves_original(from)
                        || state.preserves_original(to)
                        || source == Fact::Original
                        || target == Fact::Original
                        || (source != Fact::Bottom
                            && target != Fact::Bottom
                            && (source == Fact::Numeric) != (target == Fact::Numeric))
                        || source
                            .integer()
                            .zip(target.integer())
                            .is_some_and(|(source, target)| source != target))
                {
                    self.require(id, from, Demand::Original);
                    self.require(id, to, Demand::Original);
                }
                self.flow(id, to, from);
                self.update(id, to, self.analysis.states[id].value(from));
                return Ok(());
            }
            Constraint::Op { op, kind } => (op, kind),
        };
        if let OperationKind::Call { asynchronous } = kind
            && let Some(callee) = crate::calls::callee(ctx, op)
            && let Some(generic) = self.analysis.generic_context(&callee)
        {
            let first = self.analysis.states[generic].callers.insert((id, index));
            let current = self.analysis.states[id].summary.effects;
            let effects = self.analysis.bodies[&self.analysis.keys[id].function]
                .effects
                .inherit(
                    current,
                    self.analysis.states[generic].summary.effects,
                    op,
                    !asynchronous,
                );
            if effects != current {
                self.analysis.states[id].summary.effects = effects;
                self.notify_callers(id);
            }
            let Transition { previous, next } = if self.analysis.keys[id].specialize {
                self.select_call(ctx, id, op, &callee, asynchronous)?
            } else {
                Transition {
                    previous: Some(generic),
                    next: Some(generic),
                }
            };
            let operation = op.deref(ctx);
            binding::rewire(
                &mut Caller {
                    solver: self,
                    operation: &operation,
                    site: (id, index),
                },
                previous,
                next,
                first,
                operation.get_num_operands(),
                operation.get_num_results(),
            );
            if let Some(child) = next {
                self.heap_call_results(ctx, id, index, child, op)?;
                self.call_results(ctx, id, child, op, asynchronous);
            }
            return Ok(());
        }
        self.operation_effects(ctx, id, op, kind);
        let operation = op.deref(ctx);
        let dynamic = Operation::get_op_dyn(op, ctx);
        let branch = op_cast::<dyn BranchOpInterface>(&*dynamic);
        let arithmetic = if dynamic.is::<BinaryOp>() {
            integer_arithmetic(ctx, op)
        } else {
            None
        };
        if !matches!(kind, OperationKind::Await | OperationKind::PromiseValue) && branch.is_none() {
            for value in operation.operands() {
                if value.get_type(ctx).deref(ctx).is::<PromiseType>() {
                    self.require(id, value, Demand::Original);
                }
            }
        }
        let heap_facts = self.heap_operation(ctx, id, index, op, kind)?;
        if branch.is_some() {
            for (position, input) in operation.operands().enumerate() {
                if pliron_control::forwarded_operand(ctx, op, position).is_none() {
                    self.require(id, input, Demand::Observed(None));
                }
            }
        } else if !matches!(
            kind,
            OperationKind::Return
                | OperationKind::Call { .. }
                | OperationKind::NumericCast
                | OperationKind::Await
                | OperationKind::PromiseValue
        ) && arithmetic.is_none()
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
                let declared = declared(
                    &self.analysis.bodies[&key.function].declared_results,
                    position,
                )
                .filter(|_| {
                    !value
                        .get_type(ctx)
                        .deref(ctx)
                        .is::<crate::types::BigIntType>()
                });
                let required = key.signature.results[position];
                let (incoming, demand) = required.return_value(
                    self.analysis.states[id].value(value),
                    declared,
                    self.analysis.bodies[&key.function].external,
                );
                self.require(id, value, demand);
                let representation = Representation::value(
                    self.analysis.keys[id].specialize && required != ResultDomain::Original,
                    None,
                );
                let (updated, widened) = self.analysis.states[id].results[position]
                    .facts
                    .join(incoming, representation);
                changed |= updated;
                self.analysis.range_widenings += usize::from(widened);
            }
            if changed {
                self.notify_callers(id);
            }
            return Ok(());
        }
        if Operation::get_op::<CompareOp>(op, ctx).is_some()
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
            let mut facts = self.result_facts(ctx, id, op, result, (kind, heap_facts), arithmetic);
            let absence = crate::optional::literal_absence(&*dynamic);
            facts.regex = if let Some(re) = dynamic.downcast_ref::<crate::RegexConstOp>() {
                match re.literal(ctx).shape(ctx) {
                    Ok(shape) => Some(shape),
                    Err(error) => return pliron::input_err_noloc!(error),
                }
            } else {
                match kind {
                    OperationKind::Intrinsic(Intrinsic::RegexClone) => {
                        self.analysis.states[id]
                            .value(operation.get_operand(0))
                            .regex
                    }
                    _ if absence.is_some() => None,
                    OperationKind::Read { .. }
                    | OperationKind::Combine(crate::Combinator::Race) => {
                        heap_facts.map_or(Some(crate::RegexShape::default()), |facts| facts.regex)
                    }
                    _ if let Some(operand) = kind.aliased_operand() => {
                        self.analysis.states[id]
                            .value(operation.get_operand(operand))
                            .regex
                    }
                    _ => Some(crate::RegexShape::default()),
                }
            };
            facts.presence = if let Some(absence) = absence {
                Presence::absent(absence)
            } else if dynamic.is::<crate::WrapOp>() {
                Presence::PRESENT
            } else if let Some(cast) = dynamic.downcast_ref::<crate::OptionalCastOp>() {
                self.analysis.states[id]
                    .value(cast.get_operand(ctx))
                    .presence
                    .intersect(Presence::declared(ctx, result.get_type(ctx)))
            } else if dynamic.is::<crate::FieldGetOp>()
                && let Some(facts) = heap_facts
            {
                facts.presence
            } else {
                Presence::declared(ctx, result.get_type(ctx))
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
        (kind, heap_facts): (OperationKind, Option<ValueFacts>),
        arithmetic: Option<BinaryKind>,
    ) -> ValueFacts {
        let operation = op.deref(ctx);
        let projection = matches!(kind, OperationKind::Await | OperationKind::PromiseValue);
        let input_index = match kind {
            OperationKind::Await | OperationKind::PromiseValue => Some(0),
            other => other.promise_payload(),
        };
        if let Some(index) = input_index {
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
        if kind == OperationKind::ToNumber {
            // An absent operand can yield NaN even when every present value is an integer.
            let input = operation.get_operand(0);
            let value = self.analysis.states[id].value(input);
            let domain = value
                .domain
                .join(Fact::Original, value.range, Range::Unknown);
            return ValueFacts::numeric(domain, Range::Unknown);
        }
        if let Some(kind) = arithmetic {
            let (lhs, rhs) = (operation.get_operand(0), operation.get_operand(1));
            let bigint = result
                .get_type(ctx)
                .deref(ctx)
                .is::<crate::types::BigIntType>();
            if bigint {
                // A WIT input bounds its value, not the result of arbitrary-precision arithmetic.
                let domain = self.analysis.keys[id]
                    .specialize
                    .then(|| {
                        constant_bigint_domain(ctx, kind, [lhs, rhs]).or_else(|| {
                            matches!(kind, BinaryKind::Add | BinaryKind::Sub | BinaryKind::Mul)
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
        if let Some(binary) = Operation::get_op::<BinaryOp>(op, ctx)
            && binary.kind(ctx) == BinaryKind::Rem
        {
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
                None,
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
        let number = integral(ctx, op);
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
            Range::clamp(value.interval(), fact.integer())
        } else if kind == OperationKind::Length
            || kind == OperationKind::Intrinsic(Intrinsic::BytesLength)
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

impl Returns<Value> for Solver {
    fn count(&self, child: usize, position: usize) -> usize {
        let body = &self.analysis.bodies[&self.analysis.keys[child].function];
        body.returns.get(position).map_or(0, ISet::len)
    }

    fn demand(&self, child: usize, position: usize) -> Demand {
        self.analysis.states[child].results[position].demand
    }

    fn value(&mut self, child: usize, position: usize, i: crate::scan::Position) -> Value {
        #[cfg(test)]
        {
            self.analysis.call_work.returns += 1;
        }
        self.analysis.bodies[&self.analysis.keys[child].function].returns[position][i.index()]
    }

    fn require(&mut self, id: usize, value: Value, demand: Demand) {
        if demand == Demand::None {
            return;
        }
        let entry = self.analysis.states[id].values.entry(value).or_default();
        let before = *entry;
        if entry.require(demand) {
            let after = *entry;
            self.changed(id, value, Some((before, after)));
        }
    }
}
