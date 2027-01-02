//! Cached numeric, runtime-effect and parameter-provenance constraints over SSA values.
//!
//! Contexts are keyed by argument and result domains. A single worklist propagates
//! representation facts forward and required widths backward, including recursive calls.
//! Rewriting runs after the analysis converges, fixing semantic wrap points before
//! SCCP, inlining and other algebraic transformations.
use crate::{
    attrs::{BinaryKind, attribute, set_attribute},
    calls::{FunctionId, Functions},
    contracts::OperationKind,
    integers::MirInteger,
    rows::Rows,
    types::PromiseType,
};
use pliron::{
    builtin::{
        attributes::{IdentifierAttr, TypeAttr},
        op_interfaces::SymbolOpInterface,
        ops::FuncOp,
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    identifier::Identifier,
    op::Op,
    operation::Operation,
    pass::{Analysis, AnalysisManager},
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    utils::table::{HMap, HSet, IMap, ISet, SmallSet},
    value::Value,
};
use std::collections::BTreeSet;

mod carriers;
mod domains;
use carriers::{Demand, Fact, Width};
use perry_abi::layout::{
    descriptor::Repr,
    numeric::{Integer, Interval},
    range::{Feedback, ObservedBits, Operand, Operator, Precision, Range, Side},
};
pub(crate) mod guards;
mod heap;
pub(crate) mod paths;
mod ports;
mod receivers;
mod rewrite;
use ports::{ArgumentDomain, Contract, ResultDomain};
mod requirements;
use requirements::{Argument, Dependency, Job as Work, Port, Queue, declared};
mod binding;
use binding::{Binding, Declared, Family, Key};
mod transfer;
use crate::literals::{integral, literal};
use domains::{arithmetic_range, comparison_domain, precision};
pub(crate) use rewrite::specialize;
mod value;
use value::{Outcomes, Presence, Representation, ValueFacts, ValueState};
mod outcomes;
pub(crate) use outcomes::project_fulfilled;

crate::rows::row_ids!(ContextId);

pliron::dict_key!(WIT_SIGNATURE, "perry_wit_signature");
pliron::dict_key!(SPECIALIZATION, "perry_specialization");

/// Attach validated WIT numeric constraints before optimizing a source function.
pub fn constrain_signature(
    ctx: &mut Context,
    function: &FuncOp,
    args: Vec<TypeHandle>,
    results: Vec<TypeHandle>,
) {
    let signature = FunctionType::get(ctx, args, results);
    let signature = TypeAttr::new(signature.into());
    set_attribute(ctx, function.get_operation(), &WIT_SIGNATURE, signature);
}

/// Return the attached WIT signature constraint, if any.
pub fn wit_signature(ctx: &Context, function: &FuncOp) -> Option<TypeHandle> {
    attribute::<TypeAttr>(ctx, function.get_operation(), &WIT_SIGNATURE)
        .map(|attr| attr.get_type(ctx))
}

/// Entry points the host or runtime can reach without an incoming MIR call.
fn is_entry(ctx: &Context, function: &FuncOp) -> bool {
    let name = function.get_symbol_name(ctx);
    crate::calls::is_exported(ctx, function)
        || crate::calls::is_finalization_job(ctx, function)
        || name.as_ref() == crate::globals::INITIALIZER
        || name.as_ref() == "perry_main"
}

pub(crate) fn specialization(ctx: &Context, function: &FuncOp) -> Option<Identifier> {
    attribute::<IdentifierAttr>(ctx, function.get_operation(), &SPECIALIZATION).map(Into::into)
}

/// Implementation selected for a constrained boundary, or the original function.
pub fn specialized_implementation(ctx: &Context, function: &FuncOp) -> Identifier {
    specialization(ctx, function).unwrap_or_else(|| function.get_symbol_name(ctx))
}

#[derive(Clone, Copy)]
enum Constraint {
    Op {
        op: Ptr<Operation>,
        kind: OperationKind,
        target: Option<FunctionId>,
        has_aggregate: bool,
        has_promise_operand: bool,
    },
    Edge {
        from: Value,
        to: Value,
        promise: bool,
        aggregate: bool,
    },
}

struct Dependents {
    ranges: HMap<Value, std::ops::Range<u32>>,
    edges: Box<[Dependency]>,
}

impl Dependents {
    fn build(entries: Vec<(Value, Dependency)>) -> Self {
        debug_assert!(entries.len() <= u32::MAX as usize);
        let mut ranges: HMap<Value, std::ops::Range<u32>> = HMap::new();
        for &(value, _) in &entries {
            ranges.entry(value).or_insert(0..0).end += 1;
        }
        let mut total = 0u32;
        for range in ranges.unstable_values_mut() {
            let count = range.end;
            *range = total..total;
            total += count;
        }
        let mut edges = vec![
            Dependency {
                constraint: 0,
                port: Port::Operand,
            };
            entries.len()
        ];
        for (value, edge) in entries {
            if let Some(range) = ranges.get_mut(&value) {
                edges[range.end as usize] = edge;
                range.end += 1;
            }
        }
        Self {
            ranges,
            edges: edges.into_boxed_slice(),
        }
    }

    fn get(&self, value: &Value) -> &[Dependency] {
        self.ranges
            .get(value)
            .map_or(&[], |r| &self.edges[r.start as usize..r.end as usize])
    }
}

struct Body {
    function: FuncOp,
    /// The function's own type, resolved once so later phases need not re-check it.
    signature: TypedHandle<FunctionType>,
    constraints: Box<[Constraint]>,
    dependents: Dependents,
    dominating_orders: HMap<Ptr<Operation>, Box<[guards::Order]>>,
    parameters: ISet<Value>,
    returns: std::rc::Rc<[Box<[Value]>]>,
    wit: Option<Declared>,
    effects: crate::effects::Effects,
    external: bool,
}

impl Body {
    fn needs_integers(&self, ctx: &Context, persistent: bool) -> bool {
        self.wit.is_some() && (persistent || !crate::calls::is_exported(ctx, &self.function))
            || self.constraints.iter().any(|c| {
                let Constraint::Op { op, kind, .. } = *c else {
                    return false;
                };
                let operation = op.deref(ctx);
                matches!(kind, OperationKind::Intrinsic(i) if i.word_operator().is_some())
                    || matches!(
                        kind,
                        OperationKind::Binary {
                            op: BinaryKind::Rem,
                            ..
                        }
                    )
                    || kind == OperationKind::NumericCast
                        && Integer::from_type(ctx, operation.get_result(0).get_type(ctx)).is_some()
                    || operation
                        .operands()
                        .chain(operation.results())
                        .any(|v| v.get_type(ctx).deref(ctx).is::<crate::types::BigIntType>())
            })
    }

    fn constraint(&self, index: usize) -> Constraint {
        self.constraints[index]
    }

    fn declared_args(&self) -> &[Option<Integer>] {
        self.wit.as_ref().map_or(&[], |w| &w.args)
    }

    fn declared_results(&self) -> &[Option<Integer>] {
        self.wit.as_ref().map_or(&[], |w| &w.results)
    }

    fn contract(&self, asynchronous: bool) -> Contract<'_> {
        Contract {
            args: self.declared_args(),
            results: self.declared_results(),
            asynchronous,
        }
    }

    fn new(
        ctx: &Context,
        function: FuncOp,
        effects: crate::effects::Effects,
        operations: Vec<(Ptr<Operation>, OperationKind, Option<FunctionId>)>,
        retained: &mut ISet<Value>,
        dominance: &mut DomInfo,
    ) -> Result<Self> {
        let fn_ty = function.get_type(ctx);
        let mut constraints = Vec::with_capacity(operations.len());
        let mut dependent_entries = Vec::with_capacity(operations.len() * 2);
        let mut listen = |value, constraint, port| {
            dependent_entries.push((value, Dependency { constraint, port }));
        };
        use crate::{foreign::Phase, intrinsics::Intrinsic};
        let mut returns = Vec::<ISet<Value>>::new();
        let wit = wit_signature(ctx, &function)
            .map(|ty| TypedHandle::<FunctionType>::from_handle(ty, ctx))
            .transpose()?
            .map(|ty| Declared::of(ctx, ty));
        let exported = crate::calls::is_exported(ctx, &function);
        let guards = guards::Orders::of(ctx, &function);
        let mut dominating_orders = HMap::new();
        for (op, kind, target) in operations {
            let index = constraints.len();
            if kind == OperationKind::JsonDecode && Operation::is_op::<crate::JsonCopyOp>(op, ctx) {
                op.deref(ctx).verify(ctx)?;
            }
            let operation = op.deref(ctx);
            let call = target.is_some();
            let mut has_aggregate = false;
            let mut has_promise_operand = false;
            if kind == OperationKind::Return {
                let width = returns.len().max(operation.get_num_operands());
                returns.resize_with(width, ISet::default);
                for (site, value) in returns.iter_mut().zip(operation.operands()) {
                    site.insert(value);
                }
            }
            for (i, value) in operation.operands().enumerate() {
                let ty = value.get_type(ctx);
                has_aggregate |= heap::aggregate(ctx, ty);
                has_promise_operand |= ty.deref(ctx).is::<PromiseType>();
                let escapes = match kind {
                    OperationKind::Foreign(Phase::Start)
                    | OperationKind::Raise
                    | OperationKind::Return => true,
                    OperationKind::Call { asynchronous } => asynchronous || !call,
                    OperationKind::Mutate(mutation) => mutation.stored_operand() == Some(i),
                    OperationKind::Intrinsic(Intrinsic::ExceptionSetCause)
                    | OperationKind::PromiseSettle(_) => i == 1,
                    _ => false,
                };
                if escapes && crate::types::is_reference(ctx, ty) {
                    retained.insert(value);
                }
                // Edge constraints own forwarded operands and branch conditions have fixed demand.
                if call {
                    listen(
                        value,
                        index,
                        Port::Input(i, ports::argument_kind(ctx, value)),
                    );
                } else if operation.get_num_successors() == 0 {
                    listen(value, index, Port::Operand);
                }
            }
            for (i, value) in operation.results().enumerate() {
                has_aggregate |= heap::aggregate(ctx, value.get_type(ctx));
                if kind.reads_demand() {
                    listen(
                        value,
                        index,
                        if call { Port::Output(i) } else { Port::Demand },
                    );
                }
            }
            if kind.integer_arithmetic().is_some()
                && let Some(block) = operation.get_parent_block()
            {
                let mut holding = Vec::new();
                for value in operation.operands() {
                    for order in guards.at(ctx, dominance, block, value) {
                        listen(order.smaller, index, Port::Operand);
                        listen(order.larger, index, Port::Operand);
                        holding.push(order);
                    }
                }
                if !holding.is_empty() {
                    dominating_orders.insert(op, holding.into_boxed_slice());
                }
            }
            constraints.push(Constraint::Op {
                op,
                kind,
                target,
                has_aggregate,
                has_promise_operand,
            });
            if operation.get_num_successors() > 0 {
                for (position, to) in pliron_control::forwarded_arguments(ctx, op) {
                    let from = operation.get_operand(position);
                    let index = constraints.len();
                    let ty = from.get_type(ctx);
                    let promise = ty.deref(ctx).is::<PromiseType>();
                    let aggregate = heap::aggregate(ctx, ty);
                    constraints.push(Constraint::Edge {
                        from,
                        to,
                        promise,
                        aggregate,
                    });
                    listen(from, index, Port::Operand);
                    let port = if promise {
                        Port::JoinedPromise
                    } else {
                        Port::Demand
                    };
                    listen(to, index, port);
                }
            }
        }
        Ok(Self {
            external: exported || wit.is_some(),
            wit,
            function,
            signature: fn_ty,
            effects,
            constraints: constraints.into(),
            dependents: Dependents::build(dependent_entries),
            dominating_orders,
            parameters: function
                .get_entry_block(ctx)
                .deref(ctx)
                .arguments()
                .collect(),
            returns: returns
                .into_iter()
                .map(|sites| sites.into_iter().collect())
                .collect(),
        })
    }
}

/// Precision budgets for one compilation's alias and call-context analysis.
#[pliron::derive::pliron_attr(name = "perry.fact_limits", format, verifier = "succ")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FactLimits {
    pub max_origins: usize,
    pub max_precise_contexts: usize,
}

impl Default for FactLimits {
    fn default() -> Self {
        Self {
            max_origins: 32,
            max_precise_contexts: 32,
        }
    }
}

pliron::dict_key!(FACT_LIMITS, "perry_fact_limits");

impl FactLimits {
    pub fn set(self, ctx: &mut Context, module: Ptr<Operation>) {
        set_attribute(ctx, module, &FACT_LIMITS, self);
    }
}

#[derive(Default)]
struct State {
    values: HMap<Value, ValueState>,
    calls: IMap<Ptr<Operation>, Binding>,
    results: Vec<ResultFact>,
    callers: BTreeSet<(ContextId, usize)>,
    summary: crate::effects::Summary,
    heap_values: HMap<Value, heap::CellId>,
}

#[derive(Clone, Copy, Default)]
struct ResultFact {
    facts: ValueFacts,
    demand: Demand,
    heap: Option<heap::CellId>,
}

impl State {
    fn child(&self, op: Ptr<Operation>) -> Option<ContextId> {
        self.calls.get(&op).and_then(|link| link.child())
    }

    fn result(&mut self, position: usize) -> &mut ResultFact {
        &mut self.results[position]
    }

    fn value(&self, value: Value) -> ValueFacts {
        self.values
            .get(&value)
            .map_or(ValueFacts::default(), ValueState::facts)
    }
    fn fact(&self, value: Value) -> Fact {
        self.value(value).domain
    }
    fn range(&self, value: Value) -> Range {
        self.value(value).range
    }
    fn usage(&self, value: Value) -> Demand {
        self.values
            .get(&value)
            .map_or(Demand::None, ValueState::demand)
    }
    fn is_constrained(&self, value: Value) -> bool {
        matches!(self.usage(value), Demand::Truncated(_))
    }
    fn preserves_original(&self, value: Value) -> bool {
        self.usage(value) == Demand::Original
    }
    fn width(&self, value: Value) -> Option<Integer> {
        self.usage(value).register()
    }

    fn representation(&self, value: Value) -> Option<Integer> {
        match self.fact(value) {
            Fact::Integer(integer) => Some(integer),
            // A literal takes a demanded width only when every value it can hold fits.
            Fact::Literal => self
                .width(value)
                .filter(|&required| self.range(value).fits(required)),
            _ => None,
        }
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Default)]
pub(crate) struct CallWork {
    pub(crate) decisions: usize,
    pub(crate) slots: usize,
    pub(crate) arguments: usize,
    pub(crate) returns: usize,
}

/// Cached analysis result for an unchanged module. Domain propagation implements Perry
/// semantics on top of pliron scheduling, cloning, verification, and invalidation infrastructure.
#[derive(Default)]
pub struct ProgramFacts {
    names: HMap<Identifier, FunctionId>,
    functions: HMap<Ptr<Operation>, FunctionId>,
    bodies: Rows<FunctionId, Body>,
    generic: Rows<FunctionId, ContextId>,
    keys: Rows<ContextId, Key>,
    states: Rows<ContextId, State>,
    pub(crate) constraint_visits: usize,
    #[cfg(test)]
    pub(crate) call_work: CallWork,
    /// Alias sets collapsed to a typed summary after exceeding 32 allocation sites.
    pub(crate) summarized_heap_sets: usize,
    /// Requests served by the shared summary after a function reaches its precision limit.
    pub(crate) summarized_contexts: usize,
    /// Value or result intervals widened to domain bounds after expanding more than once.
    range_widenings: usize,
    heap: heap::HeapFacts,
    has_array_holes: bool,
    has_array_properties: bool,
}

#[derive(Debug, thiserror::Error)]
#[error("function {0} has no effect summary")]
struct MissingEffects(Identifier);

impl ProgramFacts {
    fn body(&self, id: ContextId) -> &Body {
        &self.bodies[self.keys[id].body]
    }

    fn generic_context(&self, name: &Identifier) -> Option<ContextId> {
        self.names.get(name).map(|&id| self.generic[id])
    }

    fn context_of(&self, function: Ptr<Operation>) -> Option<ContextId> {
        self.functions.get(&function).map(|&id| self.generic[id])
    }

    fn callees(&self, id: ContextId) -> impl Iterator<Item = ContextId> {
        self.states[id].calls.values().filter_map(Binding::child)
    }

    fn specialized_callers(&self, id: ContextId) -> impl Iterator<Item = ContextId> {
        let callers = self.states[id].callers.iter().map(|&(caller, _)| caller);
        callers.filter(|&caller| self.keys[caller].specialize)
    }

    fn unreferenced_entry(&self, entry: &FuncOp, id: ContextId, active: &ISet<ContextId>) -> bool {
        self.states[id].callers.is_empty()
            && self
                .context_of(entry.get_operation())
                .is_none_or(|generic| !active.contains(&generic))
    }
    fn affected(
        &self,
        changes: impl Iterator<Item = ContextId>,
        active: impl Fn(ContextId) -> bool,
    ) -> ISet<ContextId> {
        let changed = changes.filter(|&id| self.keys[id].specialize);
        crate::reachable(changed.collect(), |id, visit| {
            self.specialized_callers(id)
                .filter(|&caller| active(caller))
                .for_each(visit)
        })
    }

    fn state_of(&self, function: &FuncOp) -> Option<&State> {
        self.context_of(function.get_operation())
            .map(|id| &self.states[id])
    }

    pub fn effects(&self, function: &Identifier) -> Option<&crate::effects::Summary> {
        self.generic_context(function)
            .map(|id| &self.states[id].summary)
    }

    /// A resolved function must have been included in this analysis.
    pub fn function_summary(
        &self,
        ctx: &Context,
        function: &FuncOp,
    ) -> Result<&crate::effects::Summary> {
        self.state_of(function).map_or_else(
            || {
                pliron::input_err!(
                    function.loc(ctx).clone(),
                    MissingEffects(function.get_symbol_name(ctx))
                )
            },
            |state| Ok(&state.summary),
        )
    }

    /// The interval `value` lies in under every call context of its function, when proven.
    /// A bounded value is integral even if its type is a number: intervals start from integer
    /// constants and grow only through `+`, `-` and `*` of bounded operands.
    pub fn integral_interval(&self, ctx: &Context, value: Value) -> Option<Interval> {
        self.range(ctx, value).interval()
    }

    /// Whether every observed value is an integer exactly representable as a number.
    pub fn exact_integer(&self, ctx: &Context, value: Value) -> bool {
        let range = self.range(ctx, value);
        matches!(range, Range::Bounds(_)) && range.fits_exact_number()
    }

    fn range(&self, ctx: &Context, value: Value) -> Range {
        self.value_facts(ctx, value)
            .map_or(Range::Unknown, |facts| facts.range)
    }

    pub fn regex_shape(&self, ctx: &Context, value: Value) -> crate::RegexShape {
        self.value_facts(ctx, value)
            .and_then(|facts| facts.regex)
            .unwrap_or_default()
    }

    /// Whether a reachable value can only be null or undefined.
    pub fn definitely_absent(&self, ctx: &Context, value: Value) -> bool {
        let states = self.presence(ctx, value);
        states.absent.is_some() && !states.present
    }

    fn presence(&self, ctx: &Context, value: Value) -> Presence {
        self.value_facts(ctx, value).map_or_else(
            || Presence::declared(ctx, value.get_type(ctx)),
            |facts| facts.presence,
        )
    }

    fn value_facts(&self, ctx: &Context, value: Value) -> Option<ValueFacts> {
        self.context(ctx, value)
            .map(|id| self.states[id].value(value))
    }
    fn context(&self, ctx: &Context, value: Value) -> Option<ContextId> {
        let mut parent = value
            .get_parent_block(ctx)
            .and_then(|block| block.deref(ctx).get_parent_op(ctx));
        while let Some(op) = parent {
            if let Some(context) = self.context_of(op) {
                return Some(context);
            }
            parent = op.deref(ctx).get_parent_op(ctx);
        }
        None
    }

    /// Generic and specialized context counts of `function`, for testing the context budget.
    #[cfg(test)]
    pub(crate) fn context_counts(&self, function: &Identifier) -> (usize, usize) {
        let Some(&body) = self.names.get(function) else {
            return (0, 0);
        };
        self.keys
            .values()
            .filter(|k| k.body == body)
            .fold((0, 0), |(generic, specialized), key| {
                if key.specialize {
                    (generic, specialized + 1)
                } else {
                    (generic + 1, specialized)
                }
            })
    }
}

struct Solver {
    retained: ISet<Value>,
    limits: FactLimits,
    analysis: ProgramFacts,
    families: Rows<FunctionId, Family>,
    work: Queue,
    started: (usize, usize),
}

impl Solver {
    fn allocate_context(&mut self, ctx: &Context, key: Key) -> Result<ContextId> {
        let body = &self.analysis.bodies[key.body];
        let mut state = State {
            results: vec![ResultFact::default(); key.signature.results.len()],
            summary: crate::effects::Summary {
                effects: body.effects,
                ..Default::default()
            },
            ..State::default()
        };
        for (&parameter, domain) in body.parameters.iter().zip(&key.signature.args) {
            let fact = match *domain {
                ArgumentDomain::Integer(integer) => Fact::Integer(integer),
                ArgumentDomain::Original => Fact::Original,
            };
            let mut facts = ValueFacts::numeric(
                fact,
                if body.external {
                    Range::of(domain.integer())
                } else {
                    Range::Bottom
                },
            );
            if body.external {
                facts.regex = Some(crate::RegexShape::default());
                facts.outcome = Outcomes::unknown(ctx, parameter.get_type(ctx));
            }
            facts.presence = Presence::declared(ctx, parameter.get_type(ctx));
            state.values.insert(parameter, ValueState::new(facts));
        }
        self.analysis.keys.push(key);
        let id = self.analysis.states.push(state);
        self.work.insert(Work::Body(id.0));
        self.seed_heap_parameters(ctx, id)?;
        // The signature is fixed for this context, even when requirements propagate
        // through the parameter: conversions belong at its uses, not at its entry.
        Ok(id)
    }

    fn changed(&mut self, id: ContextId, value: Value, (before, after): (ValueState, ValueState)) {
        let body = &self.analysis.bodies[self.analysis.keys[id].body];
        let dependents = body.dependents.get(&value);
        let parameter = body.parameters.get_index_of(&value);
        let mut request = None;
        for &edge in dependents {
            let Dependency { constraint, port } = edge;
            if self.work.revisit(
                id.0,
                edge,
                self.started,
                &(before, after),
                self.analysis.keys[id].specialize,
            ) && let Constraint::Op {
                op,
                kind: OperationKind::Call { asynchronous },
                ..
            } = body.constraint(constraint)
                && let Some(link) = self.analysis.states[id].calls.get_mut(&op)
                && let Some(child) = link.child()
            {
                let callee_body = self.analysis.keys[child].body;
                let callee = &self.analysis.bodies[callee_body];
                if let Some((position, demand)) = link.refresh(
                    port,
                    callee.contract(asynchronous),
                    before,
                    after,
                    &self.families[callee_body],
                    &self.analysis.keys,
                ) {
                    request = Some((child, position, demand));
                }
            }
        }
        if self.analysis.keys[id].specialize
            && let Some(position) = parameter
            && before.demand() != after.demand()
            && declared(body.declared_args(), position).is_none()
        {
            for &(caller, index) in &self.analysis.states[id].callers {
                self.work.insert(Work::Argument(caller.0, index, position));
            }
        }
        if let Some((child, position, demand)) = request {
            self.require_result(child, position, demand);
        }
    }

    fn notify_callers(&mut self, id: ContextId) {
        for &(caller, index) in &self.analysis.states[id].callers {
            self.work.insert(Work::Operation(caller.0, index));
        }
    }
}

/// Only numeric rewriting requests specialization roots. Later passes cache generic facts.
pub struct Inference<Roots> {
    pub facts: ProgramFacts,
    roots: Roots,
}

pub type Summaries = Inference<()>;
pub(crate) type Specializations = Inference<IMap<ContextId, FuncOp>>;

impl Analysis for Specializations {
    fn name(&self) -> &str {
        "perry-specializations"
    }

    fn compute(
        root: Ptr<Operation>,
        ctx: &Context,
        analyses: &mut AnalysisManager,
    ) -> Result<Self> {
        let mut roots = IMap::default();
        let mut dominance = analyses.get_analysis_mut::<DomInfo>(root, ctx)?;
        let facts = Solver::solve(root, ctx, &mut dominance, Some(&mut roots))?;
        Ok(Self { facts, roots })
    }
}

impl Analysis for Summaries {
    fn name(&self) -> &str {
        "perry-program-facts"
    }

    fn compute(
        root: Ptr<Operation>,
        ctx: &Context,
        analyses: &mut AnalysisManager,
    ) -> Result<Self> {
        let mut dominance = analyses.get_analysis_mut::<DomInfo>(root, ctx)?;
        let facts = Solver::solve(root, ctx, &mut dominance, None)?;
        Ok(Self { facts, roots: () })
    }
}

impl ProgramFacts {
    // Escape is independent of numeric specialization. A stored, returned or
    // captured reference makes every reaching parameter observable by the caller.
    fn resolve_escapes(&mut self, ctx: &Context, live: ISet<Value>) {
        use crate::types::is_reference;
        crate::reachable(live, |v, visit| {
            if !is_reference(ctx, v.get_type(ctx)) {
                return;
            }
            if let Some(op) = v.defining_op() {
                for operand in op.deref(ctx).operands() {
                    if is_reference(ctx, operand.get_type(ctx)) {
                        visit(operand);
                    }
                }
                return;
            }
            let Some(id) = self.context(ctx, v) else {
                return;
            };
            let body = self.body(id);
            for edge in body.dependents.get(&v) {
                if let Constraint::Edge { from, to, .. } = body.constraint(edge.constraint)
                    && to == v
                {
                    visit(from);
                }
            }
            if let Some(pos) = body.parameters.get_index_of(&v) {
                self.states[id].summary.escapes.insert(pos);
                for &(caller, index) in &self.states[id].callers {
                    let key = &self.keys[caller];
                    if !key.specialize
                        && let Constraint::Op { op, .. } = self.bodies[key.body].constraint(index)
                    {
                        let arg = op.deref(ctx).get_operand(pos);
                        if is_reference(ctx, arg.get_type(ctx)) {
                            visit(arg);
                        }
                    }
                }
            }
        });
    }
}
impl Solver {
    fn solve(
        root: Ptr<Operation>,
        ctx: &Context,
        dominance: &mut DomInfo,
        mut roots: Option<&mut IMap<ContextId, FuncOp>>,
    ) -> Result<ProgramFacts> {
        let limits = attribute(ctx, root, &FACT_LIMITS).unwrap_or_default();
        let functions: Functions = crate::functions(root, ctx).into_iter().collect();
        let mut operations = functions.map(|_| Vec::new());
        let effects = crate::effects::prepare(ctx, &functions, |id, op, kind, target| {
            operations[id].push((op, kind, target))
        })?;
        let mut retained = ISet::default();
        let mut analysis = ProgramFacts::default();
        for ((&function, effects), operations) in functions.values().zip(effects).zip(operations) {
            let body = Body::new(ctx, function, effects, operations, &mut retained, dominance)?;
            let id = analysis.bodies.push(body);
            analysis.names.insert(function.get_symbol_name(ctx), id);
            analysis.functions.insert(function.get_operation(), id);
        }
        debug_assert_eq!(analysis.names.len(), functions.len());
        let has_integer_constraints = roots.is_some() && {
            let persistent = functions
                .values()
                .any(|f| f.get_symbol_name(ctx).as_ref() == crate::globals::INITIALIZER);
            analysis
                .bodies
                .values()
                .any(|body| body.needs_integers(ctx, persistent))
        };
        let mut solver = Solver {
            limits,
            retained,
            families: if roots.is_some() {
                functions.map(|_| Family::default())
            } else {
                Rows::default()
            },
            analysis,
            work: Queue::default(),
            started: (0, 0),
        };
        for body in solver.analysis.bodies.ids() {
            let Body {
                function,
                signature,
                ..
            } = solver.analysis.bodies[body];
            let declared = Declared::of(ctx, signature);
            let key = Key {
                body,
                signature: declared.bind(ResultDomain::Inferred),
                specialize: false,
            };
            let generic = solver.allocate_context(ctx, key)?;
            solver.analysis.generic.push(generic);
            let Some(roots) = roots.as_deref_mut() else {
                continue;
            };
            if specialization(ctx, &function).is_some() {
                continue;
            }
            let wit = solver.analysis.bodies[body].wit.as_ref();
            if wit.is_none() && !(has_integer_constraints && is_entry(ctx, &function)) {
                continue;
            }
            let signature = wit.unwrap_or(&declared).bind(ResultDomain::Original);
            let id = solver.admit(ctx, body, signature)?;
            roots.insert(id, function);
        }
        while let Some(item) = solver.work.pop() {
            match item {
                // Initial jobs are consecutive in allocation order. Release each before
                // processing it so a change during service can schedule another visit.
                Work::Body(id) => {
                    let count = solver.analysis.body(ContextId(id)).constraints.len();
                    solver.analysis.constraint_visits += count;
                    for i in 0..count {
                        solver.started = (id, i + 1);
                        solver.process(ctx, ContextId(id), i)?;
                    }
                    continue;
                }
                Work::Operation(id, index) => solver.process(ctx, ContextId(id), index)?,
                Work::Argument(id, index, position) => {
                    solver.argument(ctx, ContextId(id), index, position)?
                }
                Work::ResultDemand(id, position) => solver.deliver_demand(ContextId(id), position),
                Work::OpenObject(object) => solver.open_object(ctx, object)?,
                Work::Unreached(id, index) => solver.bind_unreached(ctx, ContextId(id), index)?,
            }
            solver.analysis.constraint_visits += 1;
        }
        solver.analysis.resolve_escapes(ctx, solver.retained);
        Ok(solver.analysis)
    }
}
