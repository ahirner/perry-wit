//! Runtime capabilities and transitive effects shared by optimization and ProgramFacts.
use crate::{
    calls::{CallGraph, FunctionId, Functions, is_async},
    collections::StringConstOp,
    rows::Rows,
    semantics::{OperationKind, PrimitiveSemantics},
};
use pliron::{
    builtin::{
        op_interfaces::{OneRegionInterface, SymbolOpInterface},
        ops::FuncOp,
    },
    context::{Context, Ptr},
    graph::traversals::region::sccs_in_topological_order,
    op::{Op, op_cast},
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
};
use std::collections::BTreeSet;

/// Failure outcome of a function: synchronous status return (`Throws`) or async promise
/// rejection (`Rejects`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Failure {
    #[default]
    None,
    Throws {
        escapes: bool,
    },
    Rejects {
        escapes: bool,
    },
}

impl Failure {
    pub fn throws(self) -> bool {
        matches!(self, Self::Throws { .. })
    }

    pub fn escapes(self) -> bool {
        matches!(
            self,
            Self::Throws { escapes: true } | Self::Rejects { escapes: true }
        )
    }

    pub(crate) fn raised(
        self,
        ctx: &Context,
        owner: &FuncOp,
        op: Ptr<Operation>,
        thrown: Self,
    ) -> Self {
        let escapes = self.escapes() || thrown.escapes() && !crate::exceptions::is_handled(ctx, op);
        if is_async(ctx, owner) {
            Failure::Rejects { escapes }
        } else {
            Failure::Throws { escapes }
        }
    }
}

/// Only the initializer may install edges in the permanent instance graph.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Retention {
    #[default]
    Stable,
    StoresReference,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    retention: Retention,
    pub allocates: bool,
    pub atomic_construction: bool,
    pub may_suspend: bool,
    pub may_reenter: bool,
    /// A host operation can remain pending when the source function returns.
    pub host_work: bool,
    pub writes_record: bool,
    pub writes_state: bool,
    pub(crate) shrinks_arrays: bool,
    /// An operation without an explicit mutation may write heap state its operands reach.
    pub(crate) writes_operands: bool,
    pub failure: Failure,
    /// Runtime-managed values or effectful services whose task independence is unproven.
    pub task_state: bool,
    /// An allocation site or allocating call can execute repeatedly within one task.
    pub repeated_allocations: bool,
    pub unknown_helper_bound: bool,
}

/// The heap state a client reads from the objects it tracks.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Observed {
    /// Record fields.
    Fields,
    /// Array lengths, which only a truncation lowers.
    Length,
    /// Any reachable state.
    Contents,
    /// A module binding.
    Binding,
}

impl Observed {
    pub(crate) fn changed_by(self, mutation: Mutation) -> bool {
        match self {
            Self::Fields => matches!(mutation, Mutation::Field { .. }),
            Self::Length => mutation == Mutation::Truncate,
            Self::Contents => true,
            Self::Binding => mutation == Mutation::Local,
        }
    }
}

impl Effects {
    pub fn yields_control(&self) -> bool {
        self.may_suspend || self.may_reenter
    }

    /// The caller checks before entering an allocating atomic constructor.
    pub fn may_collect(&self) -> bool {
        self.yields_control() || self.allocates && !self.atomic_construction
    }

    /// Whether a function with these effects, callees included, may change `observed` state.
    /// Other tasks and host code run while it suspends or calls out.
    pub(crate) fn may_change(&self, observed: Observed) -> bool {
        self.yields_control()
            || self.writes_operands
            || match observed {
                Observed::Fields => self.writes_record,
                Observed::Length => self.shrinks_arrays,
                Observed::Contents => self.writes_state || self.writes_record,
                Observed::Binding => self.writes_state,
            }
    }

    fn include(&mut self, callee: Self) {
        *self = Self {
            allocates: self.allocates | callee.allocates,
            may_suspend: self.may_suspend | callee.may_suspend,
            may_reenter: self.may_reenter | callee.may_reenter,
            host_work: self.host_work | callee.host_work,
            writes_record: self.writes_record | callee.writes_record,
            writes_state: self.writes_state | callee.writes_state,
            retention: self.retention.max(callee.retention),
            shrinks_arrays: self.shrinks_arrays | callee.shrinks_arrays,
            writes_operands: self.writes_operands | callee.writes_operands,
            task_state: self.task_state | callee.task_state,
            repeated_allocations: self.repeated_allocations | callee.repeated_allocations,
            unknown_helper_bound: self.unknown_helper_bound | callee.unknown_helper_bound,
            ..*self
        };
    }

    pub fn fixed_state(&self, initializer: bool) -> bool {
        match self.retention {
            Retention::Unknown => false,
            Retention::StoresReference if !initializer => false,
            _ => !initializer || self.failure == Failure::None && !self.host_work,
        }
    }

    pub fn requires_task(&self) -> bool {
        self.task_state || self.allocates || self.yields_control() || self.failure != Failure::None
    }
}

#[derive(Debug, thiserror::Error)]
#[error("{function} contains {operation} outside its atomic construction group")]
struct AtomicConstructionError {
    function: String,
    operation: String,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Summary {
    pub effects: Effects,
    /// Parameters returned, captured by an async call, or stored through an aggregate.
    pub escapes: BTreeSet<usize>,
}

/// Explicit storage mutations. Operand zero is the destination.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mutation {
    Field { slot: crate::semantics::Slot },
    Element { index: Option<usize> },
    InBoundsElement,
    Hole,
    Extend,
    Truncate,
    Local,
}

impl Mutation {
    pub(crate) fn stored_operand(self) -> Option<usize> {
        match self {
            Self::Element { index: Some(_) } | Self::InBoundsElement => Some(2),
            Self::Truncate | Self::Hole => None,
            _ => Some(1),
        }
    }
}

/// Whether an operation allocates, and whether its implementation can observe caller roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Allocation {
    None,
    /// Single-step allocation where collection may occur at the compiled safe point preceding
    /// the operation.
    Atomic,
    /// Caller roots must remain published throughout the operation.
    Conservative,
}

/// Allocation includes hidden temporaries and exception construction inside helpers.
pub(crate) fn allocation(ctx: &Context, op: Ptr<Operation>) -> Allocation {
    op_cast::<dyn PrimitiveSemantics>(Operation::get_op_dyn(op, ctx).as_ref())
        .map_or(Allocation::None, |semantics| semantics.allocation(ctx))
}

pub fn allocates(ctx: &Context, op: Ptr<Operation>) -> bool {
    allocation(ctx, op) != Allocation::None
}

/// Whether a `ty` value may refer to a record, array or JSON object.
pub(crate) fn may_hold_heap(ctx: &Context, ty: TypeHandle) -> bool {
    crate::types::references(ctx, ty).exposed
}

/// Whether running `op` is observable beyond its results: it may throw or has another side
/// effect, so dead-code elimination keeps it. A branch only transfers control; any other
/// operation without a side-effect contract is assumed observable.
pub(crate) fn observable(ctx: &Context, op: Ptr<Operation>) -> bool {
    let dynamic = Operation::get_op_dyn(op, ctx);
    match op_cast::<dyn pliron::opts::dce::SideEffects>(dynamic.as_ref()) {
        Some(effects) => effects.has_self_side_effects(ctx),
        None => !matches!(
            OperationKind::classify(ctx, op),
            OperationKind::Absent(_) | OperationKind::Branch | OperationKind::PresenceTest { .. }
        ),
    }
}

/// Whether `op` of `kind`, neither a call nor a [Mutation], may write heap state reachable from
/// its operands: an effectful intrinsic, or an observable operation of unknown kind whose
/// effects go beyond its exception.
pub(crate) fn writes_operands(ctx: &Context, op: Ptr<Operation>, kind: OperationKind) -> bool {
    let operation = op.deref(ctx);
    if operation.get_num_operands() == 0 {
        return false;
    }
    let dynamic = (kind == OperationKind::Unknown).then(|| Operation::get_op_dyn(op, ctx));
    let has_exception = dynamic
        .as_deref()
        .and_then(op_cast::<dyn PrimitiveSemantics>)
        .is_some_and(|semantics| semantics.exception(ctx).is_some());
    writes_operands_with(ctx, dynamic.as_deref(), &operation, kind, has_exception)
}

fn writes_operands_with(
    ctx: &Context,
    dynamic: Option<&dyn pliron::op::Op>,
    operation: &Operation,
    kind: OperationKind,
    has_exception: bool,
) -> bool {
    if operation.get_num_operands() == 0 {
        return false;
    }
    let unmodelled = match kind {
        OperationKind::Intrinsic(intrinsic) => {
            intrinsic.policy().effect != crate::intrinsics::ServiceEffect::Pure
        }
        OperationKind::Unknown => {
            !has_exception
                && dynamic
                    .and_then(op_cast::<dyn pliron::opts::dce::SideEffects>)
                    .is_none_or(|effects| effects.has_self_side_effects(ctx))
        }
        _ => false,
    };
    unmodelled
        && operation
            .operands()
            .any(|value| may_hold_heap(ctx, value.get_type(ctx)))
}

fn classify_op(
    ctx: &Context,
    dynamic: &dyn pliron::op::Op,
) -> (OperationKind, Allocation, Option<crate::attrs::ErrorKind>) {
    if let Some(semantics) = op_cast::<dyn PrimitiveSemantics>(dynamic) {
        (
            semantics.kind(ctx),
            semantics.allocation(ctx),
            semantics.exception(ctx),
        )
    } else if op_cast::<dyn pliron::builtin::op_interfaces::BranchOpInterface>(dynamic).is_some() {
        (OperationKind::Branch, Allocation::None, None)
    } else {
        (OperationKind::Unknown, Allocation::None, None)
    }
}

fn call_callee(
    ctx: &Context,
    op: Ptr<Operation>,
    asynchronous: bool,
) -> Option<pliron::identifier::Identifier> {
    if asynchronous {
        Operation::get_op::<crate::AsyncCallOp>(op, ctx).map(|call| call.callee(ctx))
    } else {
        Operation::get_op::<crate::CallOp>(op, ctx).map(|call| call.callee(ctx))
    }
}

fn cyclic_blocks(
    ctx: &Context,
    function: &FuncOp,
) -> pliron::utils::table::HSet<Ptr<pliron::basic_block::BasicBlock>> {
    use pliron::linked_list::ContainsLinkedList;
    let region = function.get_region(ctx);
    let mut blocks = region.deref(ctx).iter(ctx);
    if let (Some(only), None) = (blocks.next(), blocks.next()) {
        let self_loop = only
            .deref(ctx)
            .get_terminator(ctx)
            .is_some_and(|term| term.deref(ctx).successors().any(|succ| succ == only));
        let mut set = pliron::utils::table::HSet::new();
        if self_loop {
            set.insert(only);
        }
        return set;
    }
    sccs_in_topological_order(ctx, &region)
        .into_iter()
        .filter(|component| component.is_cyclic)
        .flat_map(|component| component.nodes)
        .collect()
}

/// Resolve context-independent effects once. Failure still depends on handlers and promise outcomes.
pub(crate) fn prepare(
    ctx: &Context,
    functions: &Functions,
    mut visit: impl FnMut(FunctionId, Ptr<Operation>, OperationKind, Option<FunctionId>),
) -> Result<Rows<FunctionId, Effects>> {
    let mut graph = CallGraph::new(ctx, functions);
    let mut local = Rows::default();
    let mut loop_calls = functions.map(|_| Vec::new());
    for index in functions.ids() {
        let function = &functions[index];
        let meta = crate::calls::function_meta(ctx, function);
        let atomic = meta.atomic_construction;
        if atomic && meta.asynchronous {
            return pliron::verify_err!(
                function.loc(ctx),
                AtomicConstructionError {
                    function: function.get_symbol_name(ctx).to_string(),
                    operation: "async function".into()
                }
            );
        }
        let mut effects = Effects {
            atomic_construction: atomic,
            allocates: meta.asynchronous,
            may_suspend: meta.asynchronous,
            ..Effects::default()
        };
        let cyclic_blocks = cyclic_blocks(ctx, function);
        let has_cycles = !cyclic_blocks.is_empty();
        for (block, op) in crate::block_operations(ctx, function) {
            let dynamic = Operation::get_op_dyn(op, ctx);
            let (kind, allocation, exc) = classify_op(ctx, dynamic.as_ref());
            let (call, async_call) = match kind {
                OperationKind::Call { asynchronous } => (true, asynchronous),
                _ => (false, false),
            };
            let target = if call {
                call_callee(ctx, op, async_call).and_then(|name| graph.connect(index, &name))
            } else {
                None
            };
            visit(index, op, kind, target);
            let intrinsic = match kind {
                OperationKind::Intrinsic(i) => Some(i),
                _ => None,
            };
            let wait = kind == OperationKind::Await;
            let foreign = matches!(kind, OperationKind::Foreign(_));
            if atomic {
                let closed = !call
                    || target
                        .is_some_and(|i| crate::calls::is_atomic_construction(ctx, &functions[i]));
                let unsafe_effect =
                    allocation == Allocation::Conservative || async_call || wait || foreign;
                if !closed || unsafe_effect {
                    let operation = intrinsic.map_or_else(
                        || Operation::get_opid(op, ctx).to_string(),
                        |i| i.name().to_owned(),
                    );
                    return pliron::verify_err!(
                        dynamic.loc(ctx),
                        AtomicConstructionError {
                            function: function.get_symbol_name(ctx).to_string(),
                            operation
                        }
                    );
                }
            }
            effects.writes_record |= matches!(kind, OperationKind::Mutate(Mutation::Field { .. }));
            effects.writes_state |= matches!(kind, OperationKind::Mutate(_)) || foreign;
            effects.shrinks_arrays |= kind == OperationKind::Mutate(Mutation::Truncate);
            let operation = op.deref(ctx);
            let opaque_write =
                writes_operands_with(ctx, Some(dynamic.as_ref()), &operation, kind, exc.is_some());
            effects.writes_operands |= opaque_write;
            // The destination may be an alias of any retained child. Extension
            // can replace the backing allocation even for scalar arrays.
            let retention = match kind {
                OperationKind::Mutate(
                    m @ (Mutation::Local | Mutation::Field { .. } | Mutation::InBoundsElement),
                ) if m.stored_operand().is_some_and(|i| {
                    !crate::types::is_reference(ctx, operation.get_operand(i).get_type(ctx))
                }) && allocation == Allocation::None =>
                {
                    Retention::Stable
                }
                OperationKind::Mutate(_) => Retention::StoresReference,
                OperationKind::Intrinsic(
                    crate::Intrinsic::BytesSet
                    | crate::Intrinsic::BytesLength
                    | crate::Intrinsic::BytesGet
                    | crate::Intrinsic::BytesNew,
                ) => Retention::Stable,
                OperationKind::Intrinsic(i)
                    if i.policy().effect != crate::intrinsics::ServiceEffect::Pure
                        || operation
                            .operands()
                            .any(|v| crate::types::is_reference(ctx, v.get_type(ctx))) =>
                {
                    Retention::Unknown
                }
                OperationKind::PromiseSettle(_) | OperationKind::Foreign(_) => Retention::Unknown,
                _ if opaque_write
                    || crate::is_any::<(
                        crate::NativeJsonOp,
                        crate::JsonBoxOp,
                        crate::InstallCallableMetaOp,
                    )>(ctx, op) =>
                {
                    Retention::Unknown
                }
                _ => Retention::Stable,
            };
            effects.retention = effects.retention.max(retention);
            effects.task_state |= intrinsic
                .is_some_and(|i| i.policy().effect != crate::intrinsics::ServiceEffect::Pure)
                || operation
                    .operands()
                    .chain(operation.results())
                    .any(|value| {
                        crate::types::is_reference(ctx, value.get_type(ctx))
                            && value.defining_op().is_none_or(|def| {
                                !crate::is_any::<(StringConstOp, crate::GlobalOp)>(ctx, def)
                            })
                    });
            if !wait && (!call || async_call) {
                let throws = match intrinsic {
                    Some(i) => i.throws_at(ctx, op),
                    None => exc.is_some(),
                };
                // The raw ABI keeps the unwrap status even when a presence
                // proof removes the check and the need for a WIT error channel.
                if throws || Operation::is_op::<crate::UnwrapOp>(op, ctx) {
                    let thrown = Failure::Throws { escapes: throws };
                    effects.failure = effects.failure.raised(ctx, function, op, thrown);
                }
            }
            let allocates = allocation != Allocation::None || async_call;
            effects.allocates |= allocates;
            if has_cycles && cyclic_blocks.contains(&block) {
                effects.repeated_allocations |= allocates;
                if let Some(target) = target {
                    loop_calls[index].push(target);
                }
            }
            effects.may_suspend |= wait || async_call || matches!(kind, OperationKind::Combine(_));
            effects.may_reenter |= foreign;
            // The caller can detach a function even when it awaits the host operation itself.
            effects.host_work |= matches!(
                kind,
                OperationKind::Foreign(crate::foreign::Phase::Start) | OperationKind::Timer
            ) || intrinsic
                .is_some_and(|op| !matches!(op, crate::Intrinsic::ModuleInitialize))
                && operation.results().any(|value| {
                    value
                        .get_type(ctx)
                        .deref(ctx)
                        .is::<crate::types::PromiseType>()
                });
            effects.unknown_helper_bound |= foreign
                || intrinsic.is_some_and(|i| {
                    i.policy().allocation == Allocation::Conservative && !i.bounded_buffer(ctx, op)
                })
                || matches!(kind, OperationKind::Stringify | OperationKind::JsonDecode);
            if call && target.is_none() {
                // An unknown callee may do anything but break atomic construction.
                effects = Effects {
                    allocates: true,
                    may_suspend: true,
                    may_reenter: true,
                    host_work: true,
                    writes_record: true,
                    writes_state: true,
                    shrinks_arrays: true,
                    writes_operands: true,
                    task_state: true,
                    retention: Retention::Unknown,
                    unknown_helper_bound: true,
                    ..effects
                };
                if !async_call {
                    let thrown = Failure::Throws { escapes: true };
                    effects.failure = effects.failure.raised(ctx, function, op, thrown);
                }
            }
        }
        local.push(effects);
    }
    for group in graph.callees_first() {
        let mut summary = Effects::default();
        for &i in &group.nodes {
            summary.include(local[i]);
            for j in graph.callees(i) {
                summary.include(local[j]);
            }
            summary.repeated_allocations |= loop_calls[i].iter().any(|&j| local[j].allocates);
        }
        summary.repeated_allocations |= group.is_cyclic && summary.allocates;
        for i in group.nodes {
            local[i].include(summary);
        }
    }
    Ok(local)
}
