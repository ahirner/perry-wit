//! Cached numeric, runtime-effect and parameter-provenance constraints over SSA values.
//!
//! Contexts are keyed by argument and result domains. A single worklist propagates
//! representation facts forward and required widths backward, including recursive calls.
//! Rewriting runs after the analysis converges, fixing semantic wrap points before
//! SCCP, inlining and other algebraic transformations.
use crate::{calls::AwaitOp, scalar::NumericCastOp, semantics::OperationKind, types::PromiseType};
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
    identifier::Identifier,
    op::Op,
    operation::Operation,
    pass::{Analysis, AnalysisManager},
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    utils::table::{HMap, HSet, IMap, ISet},
    value::Value,
};
use std::collections::BTreeSet;

mod carriers;
mod domains;
use carriers::{ArgumentDomain, Fact, Range, ResultDomain};
use perry_abi::layout::numeric::{Integer, Interval};
pub(crate) mod guards;
mod heap;
pub(crate) mod paths;
mod ports;
mod rewrite;
mod selection;
use ports::{Argument, Contract, Delta, Port};
mod requirements;
use requirements::{Demand, Rows, Width, declared};
mod binding;
use binding::Signature;
use binding::{Binding, Family};
use selection::{Callee, Dependency};
mod transfer;
use domains::{MirInteger, arithmetic_range, comparison_domain, integer_arithmetic, integral};
pub(crate) use domains::{constant, literal};
#[cfg(test)]
pub(crate) use rewrite::verify_lossless_module;
pub(crate) use rewrite::{specialize, verify_lossless_operations};
mod value;
use value::{Outcomes, Presence, Representation, ValueFacts, ValueState};
mod outcomes;
pub(crate) use outcomes::project_fulfilled;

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
    function
        .get_operation()
        .deref_mut(ctx)
        .attributes
        .set(WIT_SIGNATURE.clone(), TypeAttr::new(signature.into()));
}

/// Return the attached WIT signature constraint, if any.
pub fn wit_signature(ctx: &Context, function: &FuncOp) -> Option<TypeHandle> {
    function
        .get_operation()
        .deref(ctx)
        .attributes
        .get::<TypeAttr>(&WIT_SIGNATURE)
        .map(|attr| attr.get_type(ctx))
}

/// The attached WIT signature as the function type `set_wit_signature` stores.
fn wit_function_type(
    ctx: &Context,
    function: &FuncOp,
) -> Result<Option<TypedHandle<FunctionType>>> {
    wit_signature(ctx, function)
        .map(|signature| TypedHandle::<FunctionType>::from_handle(signature, ctx))
        .transpose()
}

/// The integer domains of `signature`'s arguments and results (`None` where not an integer).
fn integer_signature(
    ctx: &Context,
    signature: TypedHandle<FunctionType>,
) -> (Vec<Option<Integer>>, Vec<Option<Integer>>) {
    let signature = signature.deref(ctx);
    let integers = |types: Vec<TypeHandle>| {
        types
            .into_iter()
            .map(|ty| Integer::from_type(ctx, ty))
            .collect()
    };
    (
        integers(signature.arg_types()),
        integers(signature.res_types()),
    )
}

/// Functions the host or the runtime enters: exports, the module initializer and `main`.
fn is_entry(ctx: &Context, function: &FuncOp) -> bool {
    let name = function.get_symbol_name(ctx);
    crate::calls::is_exported(ctx, function)
        || name.as_ref() == crate::globals::INITIALIZER
        || name.as_ref() == "perry_main"
}

/// Implementation selected for a constrained boundary, or the original function.
pub fn specialized_implementation(ctx: &Context, function: &FuncOp) -> Identifier {
    function
        .get_operation()
        .deref(ctx)
        .attributes
        .get::<IdentifierAttr>(&SPECIALIZATION)
        .map(|name| name.clone().into())
        .unwrap_or_else(|| function.get_symbol_name(ctx))
}

type Key = binding::ContextKey<Identifier>;

impl Key {
    /// The context of `function` for integer argument and result domains, no numeric arguments.
    fn new(
        function: Identifier,
        args: Vec<Option<Integer>>,
        results: Vec<Option<Integer>>,
        specialize: bool,
    ) -> Self {
        Self {
            function,
            signature: Signature {
                args: args.into_iter().map(ArgumentDomain::from).collect(),
                results: results.into_iter().map(ResultDomain::from).collect(),
            },
            specialize,
        }
    }
}

#[derive(Clone, Copy)]
enum Constraint {
    Op {
        op: Ptr<Operation>,
        kind: OperationKind,
    },
    Edge {
        from: Value,
        to: Value,
    },
}

struct Body {
    function: FuncOp,
    /// The function's own type, resolved once so later phases need not re-check it.
    signature: TypedHandle<FunctionType>,
    constraints: Vec<Constraint>,
    dependents: HMap<Value, Vec<Dependency>>,
    parameters: ISet<Value>,
    returns: Rows<Vec<Value>>,
    declared_args: Vec<Option<Integer>>,
    declared_results: Vec<Option<Integer>>,
    effects: crate::effects::LocalEffects,
    external: bool,
    has_integer_constraints: bool,
}

impl Body {
    fn contract(&self, asynchronous: bool) -> Contract<'_> {
        Contract {
            args: &self.declared_args,
            results: &self.declared_results,
            asynchronous,
        }
    }

    fn new(ctx: &Context, function: FuncOp, effects: crate::effects::LocalEffects) -> Result<Self> {
        let fn_ty = function.get_type(ctx);
        let mut constraints = Vec::new();
        let mut dependents: HMap<Value, Vec<Dependency>> = HMap::new();
        let mut listen = |value, constraint, port| {
            dependents
                .entry(value)
                .or_insert_with(|| Vec::with_capacity(2))
                .push(Dependency { constraint, port });
        };
        let mut returns = Vec::<ISet<Value>>::new();
        let signature = wit_function_type(ctx, &function)?;
        let exported = crate::calls::is_exported(ctx, &function);
        let mut has_integer_constraints = !exported && signature.is_some();
        for (_, op) in crate::block_operations(ctx, &function) {
            let index = constraints.len();
            let kind = OperationKind::classify(ctx, op);
            if kind == OperationKind::JsonDecode && Operation::is_op::<crate::JsonCopyOp>(op, ctx) {
                op.deref(ctx).verify(ctx)?;
            }
            constraints.push(Constraint::Op { op, kind });
            if kind == OperationKind::Return {
                for (pos, value) in op.deref(ctx).operands().enumerate() {
                    if pos == returns.len() {
                        returns.push(ISet::default());
                    }
                    returns[pos].insert(value);
                }
            }
            if !has_integer_constraints
                && ((Operation::get_op::<NumericCastOp>(op, ctx).is_some()
                    && Integer::from_type(ctx, op.deref(ctx).get_result(0).get_type(ctx))
                        .is_some())
                    || crate::intrinsics::intrinsic_of(ctx, op).is_some_and(|intrinsic| {
                        intrinsic == crate::intrinsics::Intrinsic::ParseInt
                            || intrinsic.int32_operands()
                    })
                    || op
                        .deref(ctx)
                        .operands()
                        .chain(op.deref(ctx).results())
                        .any(|v| v.get_type(ctx).deref(ctx).is::<crate::types::BigIntType>()))
            {
                has_integer_constraints = true;
            }
            if let OperationKind::Call { .. } = kind {
                for (position, value) in op.deref(ctx).operands().enumerate() {
                    listen(
                        value,
                        index,
                        Port::Input(position, Argument::of(ctx, value)),
                    );
                }
                for (position, value) in op.deref(ctx).results().enumerate() {
                    listen(value, index, Port::Output(position));
                }
            } else if op.deref(ctx).get_num_successors() == 0 {
                // Branch conditions have a fixed demand. Changes to forwarded values
                // already reach their destinations through the edge constraints.
                for value in op.deref(ctx).operands().chain(op.deref(ctx).results()) {
                    listen(value, index, Port::Local);
                }
            }
            for (position, to) in pliron_control::forwarded_arguments(ctx, op) {
                let from = op.deref(ctx).get_operand(position);
                let index = constraints.len();
                constraints.push(Constraint::Edge { from, to });
                listen(from, index, Port::Local);
                listen(to, index, Port::Local);
            }
        }
        let (declared_args, declared_results) = match signature {
            Some(signature) => integer_signature(ctx, signature),
            None => {
                let ty = fn_ty.deref(ctx);
                (
                    vec![None; ty.arg_types().len()],
                    vec![None; ty.res_types().len()],
                )
            }
        };
        Ok(Self {
            external: exported || signature.is_some(),
            function,
            signature: fn_ty,
            effects,
            constraints,
            dependents,
            parameters: function
                .get_entry_block(ctx)
                .deref(ctx)
                .arguments()
                .collect(),
            returns: requirements::rows(
                returns
                    .into_iter()
                    .map(|sites| sites.into_iter().collect())
                    .collect(),
            ),
            declared_args,
            declared_results,
            has_integer_constraints,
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
        module
            .deref_mut(ctx)
            .attributes
            .set(FACT_LIMITS.clone(), self);
    }
}

#[derive(Default)]
struct State {
    values: IMap<Value, ValueState>,
    calls: IMap<Ptr<Operation>, Binding>,
    results: Vec<ResultFact>,
    callers: BTreeSet<(usize, usize)>,
    origins: IMap<Value, BTreeSet<usize>>,
    summary: crate::effects::Summary,
    heap_values: IMap<Value, heap::CellId>,
}

#[derive(Clone, Copy, Default)]
struct ResultFact {
    facts: ValueFacts,
    demand: Demand,
    heap: Option<heap::CellId>,
}

impl State {
    fn child(&self, op: Ptr<Operation>) -> Option<usize> {
        self.calls.get(&op).and_then(|link| link.child())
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
pub struct ProgramFacts {
    bodies: IMap<Identifier, Body>,
    keys: Vec<Key>,
    states: Vec<State>,
    roots: Vec<(FuncOp, usize)>,
    generic: HMap<Ptr<Operation>, usize>,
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
}

#[derive(Debug, thiserror::Error)]
#[error("function {0} has no effect summary")]
struct MissingEffects(Identifier);

impl ProgramFacts {
    /// A call has one producer after specialization. During inference its provisional callees
    /// contributed to a monotone join, which can be wider than the final return domain.
    fn definition_domain(&self, ctx: &Context, id: usize, value: Value) -> Fact {
        let state = &self.states[id];
        // Await projects the payload of the selected call, including after
        // a wider provisional producer has been replaced.
        let producer = match value.defining_op() {
            Some(op) if Operation::is_op::<AwaitOp>(op, ctx) => op.deref(ctx).get_operand(0),
            _ => value,
        };
        if let Some(child) = producer.defining_op().and_then(|op| state.child(op))
            && let Some(result) = self.states[child].results.get(producer.find_index(ctx))
        {
            result.facts.domain
        } else {
            state.fact(value)
        }
    }

    fn generic_context(&self, name: &Identifier) -> Option<usize> {
        let function = self.bodies.get(name)?.function.get_operation();
        self.generic.get(&function).copied()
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
        self.generic.get(&function.get_operation()).map_or_else(
            || {
                pliron::input_err!(
                    function.loc(ctx).clone(),
                    MissingEffects(function.get_symbol_name(ctx))
                )
            },
            |&id| Ok(&self.states[id].summary),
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
        let mut parent = value
            .get_parent_block(ctx)
            .and_then(|block| block.deref(ctx).get_parent_op(ctx));
        while let Some(op) = parent {
            if let Some(&context) = self.generic.get(&op) {
                return Some(self.states[context].value(value));
            }
            parent = op.deref(ctx).get_parent_op(ctx);
        }
        None
    }

    /// Non-negative integral values, including loop-carried counts after range widening.
    pub(crate) fn is_count(&self, ctx: &Context, function: &FuncOp, value: Value) -> bool {
        let state = &self.states[self.generic[&function.get_operation()]];
        crate::optional::optional_value(ctx, value.get_type(ctx)).is_none()
            && matches!(
                state.range(value),
                Range::Bounds(Interval { lower: 0.., .. })
            )
    }

    /// Generic and specialized context counts of `function`, for testing the context budget.
    #[cfg(test)]
    pub(crate) fn context_counts(&self, function: &Identifier) -> (usize, usize) {
        self.keys.iter().filter(|k| &k.function == function).fold(
            (0, 0),
            |(generic, specialized), key| {
                if key.specialize {
                    (generic, specialized + 1)
                } else {
                    (generic + 1, specialized)
                }
            },
        )
    }
}

type Work = requirements::Job<heap::ObjectId>;
type Worklist = requirements::Queue<heap::ObjectId, HSet<Work>>;

impl crate::worklist::Marks<Work> for HSet<Work> {
    fn insert(&mut self, job: Work) -> bool {
        self.insert(job)
    }

    fn remove(&mut self, job: Work) -> bool {
        self.remove(&job)
    }
}

struct Solver {
    limits: FactLimits,
    analysis: ProgramFacts,
    families: HMap<Identifier, Family>,
    work: Worklist,
}

impl Solver {
    fn install(
        &mut self,
        ctx: &Context,
        callee: &Identifier,
        admission: binding::Admission,
    ) -> Result<usize> {
        if admission.summarized {
            self.analysis.summarized_contexts += 1;
        }
        match admission.added {
            None => Ok(admission.id),
            Some(signature) => self.allocate_context(
                ctx,
                Key {
                    function: callee.clone(),
                    signature,
                    specialize: true,
                },
            ),
        }
    }

    fn allocate_context(&mut self, ctx: &Context, key: Key) -> Result<usize> {
        let id = self.analysis.keys.len();
        let body = &self.analysis.bodies[&key.function];
        let mut state = State {
            results: vec![ResultFact::default(); key.signature.results.len()],
            summary: crate::effects::Summary {
                effects: body.effects.effects,
                ..Default::default()
            },
            ..State::default()
        };
        for (position, (&parameter, domain)) in
            body.parameters.iter().zip(&key.signature.args).enumerate()
        {
            if crate::types::is_reference(ctx, parameter.get_type(ctx)) {
                state.origins.insert(parameter, BTreeSet::from([position]));
            }
            let fact = match *domain {
                ArgumentDomain::Integer(integer) => Fact::Integer(integer),
                ArgumentDomain::Numeric => Fact::Numeric,
                ArgumentDomain::Original => Fact::Original,
            };
            let mut facts = ValueFacts::numeric(
                fact,
                domain.integer().map_or(
                    if body.external {
                        Range::Unknown
                    } else {
                        Range::Bottom
                    },
                    |domain| Range::Bounds(domain.limits()),
                ),
            );
            if body.external {
                facts.regex = Some(crate::RegexShape::default());
                facts.outcome = Outcomes::unknown(ctx, parameter.get_type(ctx));
            }
            facts.presence = Presence::declared(ctx, parameter.get_type(ctx));
            state.values.insert(parameter, ValueState::new(facts));
        }
        let constraints = body.constraints.len();
        self.analysis.keys.push(key);
        self.analysis.states.push(state);
        for constraint in 0..constraints {
            self.work.insert(Work::Operation(id, constraint));
        }
        self.seed_heap_parameters(ctx, id)?;
        // The signature is fixed for this context, even when requirements propagate
        // through the parameter: conversions belong at its uses, not at its entry.
        Ok(id)
    }

    fn changed(&mut self, id: usize, value: Value, change: Option<(ValueState, ValueState)>) {
        let body = &self.analysis.bodies[&self.analysis.keys[id].function];
        let dependents = body.dependents.get(&value).into_iter().flatten();
        let parameter = body.parameters.get_index_of(&value);
        let mut request = None;
        for &Dependency { constraint, port } in dependents {
            self.work.insert(Work::Operation(id, constraint));
            if let Some(position) = port.argument(change) {
                self.work.insert(Work::Argument(id, constraint, position));
            }
            if let Some((before, after)) = change
                && let Constraint::Op {
                    op,
                    kind: OperationKind::Call { asynchronous },
                } = body.constraints[constraint]
                && let Some(link) = self.analysis.states[id].calls.get_mut(&op)
                && let Some(child) = link.child()
            {
                let function = &self.analysis.keys[child].function;
                let callee = &self.analysis.bodies[function];
                if let Some((position, demand)) = link.refresh(
                    port,
                    callee.contract(asynchronous),
                    before,
                    after,
                    &self.families[function],
                    &self.analysis.keys,
                ) {
                    request = Some((child, position, demand));
                }
            }
        }
        if self.analysis.keys[id].specialize
            && let Some(position) = parameter
            && change.is_some_and(|(before, after)| before.demand() != after.demand())
            && declared(&body.declared_args, position).is_none()
        {
            for &(caller, index) in &self.analysis.states[id].callers {
                self.work.insert(Work::Argument(caller, index, position));
            }
        }
        if let Some((child, position, demand)) = request {
            self.require_result(child, position, demand);
        }
    }

    fn notify_callers(&mut self, id: usize) {
        for &caller in &self.analysis.states[id].callers {
            self.work.insert(Work::Operation(caller.0, caller.1));
        }
    }

    fn propagate_origins(&mut self, id: usize, from: Value, to: Value) {
        let origins = &mut self.analysis.states[id].origins;
        if from == to || !origins.contains_key(&from) {
            return;
        }
        origins.entry(to).or_default();
        let [Some(from), Some(target)] = origins.get_disjoint_mut([&from, &to]) else {
            return;
        };
        let previous = target.len();
        target.extend(from.iter().copied());
        if previous != target.len() {
            self.changed(id, to, None);
        }
    }

    fn escape(&mut self, id: usize, value: Value) {
        let state = &mut self.analysis.states[id];
        for &position in state.origins.get(&value).into_iter().flatten() {
            if state.summary.escapes.insert(position) && !self.analysis.keys[id].specialize {
                for &(caller, index) in &state.callers {
                    self.work.insert(Work::Argument(caller, index, position));
                }
            }
        }
    }
}

impl Analysis for ProgramFacts {
    fn name(&self) -> &str {
        "perry-program-facts"
    }

    fn compute(root: Ptr<Operation>, ctx: &Context, _: &mut AnalysisManager) -> Result<Self> {
        let limits = root
            .deref(ctx)
            .attributes
            .get::<FactLimits>(&FACT_LIMITS)
            .copied()
            .unwrap_or_default();
        let functions = crate::aggregates::functions(root, ctx);
        let effects = crate::effects::prepare(ctx, &functions)?;
        let mut solver = Solver {
            limits,
            analysis: Self {
                bodies: functions
                    .iter()
                    .zip(effects)
                    .map(|(&function, effects)| {
                        Ok((
                            function.get_symbol_name(ctx),
                            Body::new(ctx, function, effects)?,
                        ))
                    })
                    .collect::<Result<_>>()?,
                keys: Vec::new(),
                states: Vec::new(),
                roots: Vec::new(),
                generic: HMap::new(),
                constraint_visits: 0,
                #[cfg(test)]
                call_work: CallWork::default(),
                summarized_heap_sets: 0,
                summarized_contexts: 0,
                range_widenings: 0,
                heap: heap::HeapFacts::default(),
                has_array_holes: functions.iter().any(|function| {
                    crate::block_operations(ctx, function).any(|(_, op)| {
                        Operation::is_op::<crate::ArrayHoleOp>(op, ctx)
                            || Operation::get_op::<crate::IntrinsicOp>(op, ctx).is_some_and(|op| {
                                matches!(
                                    op.intrinsic(ctx),
                                    crate::Intrinsic::JsonDelete
                                        | crate::Intrinsic::JsonReflectDelete
                                )
                            })
                    })
                }),
            },
            families: HMap::new(),
            work: Worklist::default(),
        };
        let persistent = solver
            .analysis
            .bodies
            .keys()
            .any(|name| name.as_ref() == crate::globals::INITIALIZER);
        let has_integer_constraints = solver.analysis.bodies.values().any(|body| {
            body.has_integer_constraints
                || persistent && wit_signature(ctx, &body.function).is_some()
        });
        for function in functions {
            let name = function.get_symbol_name(ctx);
            let ty = solver.analysis.bodies[&name].signature;
            let (args, results) = integer_signature(ctx, ty);
            let generic =
                solver.allocate_context(ctx, Key::new(name.clone(), args, results, false))?;
            solver
                .analysis
                .generic
                .insert(function.get_operation(), generic);
            if function
                .get_operation()
                .deref(ctx)
                .attributes
                .0
                .contains_key(&SPECIALIZATION)
            {
                continue;
            }
            let signature = wit_function_type(ctx, &function)?;
            if signature.is_none() && !(has_integer_constraints && is_entry(ctx, &function)) {
                continue;
            }
            let (args, results) = integer_signature(ctx, signature.unwrap_or(ty));
            let mut key = Key::new(name, args, results, true);
            for result in &mut key.signature.results {
                if *result == ResultDomain::Inferred {
                    *result = ResultDomain::Original;
                }
            }
            let family = solver.families.entry(key.function.clone()).or_default();
            let admission = family.admit(
                &solver.analysis.keys,
                solver.limits.max_precise_contexts,
                key.signature,
                &Callee {
                    ctx,
                    body: &solver.analysis.bodies[&key.function],
                },
            );
            let id = solver.install(ctx, &key.function, admission)?;
            solver.analysis.roots.push((function, id));
        }
        while let Some(item) = solver.work.pop() {
            solver.analysis.constraint_visits += 1;
            match item {
                Work::Operation(id, index) => solver.process(ctx, id, index)?,
                Work::Argument(id, index, position) => solver.argument(ctx, id, index, position)?,
                Work::ResultDemand(id, position) => {
                    let body = &solver.analysis.bodies[&solver.analysis.keys[id].function];
                    let pass = body.returns.begin();
                    requirements::deliver(&mut solver, id, position, pass);
                }
                Work::OpenObject(object) => solver.open_object(ctx, object)?,
            }
        }
        Ok(solver.analysis)
    }
}
