//! Runtime capabilities and transitive effects shared by optimization and ProgramFacts.
use crate::{
    calls::{CallGraph, is_async},
    collections::StringConstOp,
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

mod summary;
pub(crate) use summary::Observed;
use summary::Retention;
pub use summary::{Effects, Failure};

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

impl Failure {
    pub(crate) fn raised(
        self,
        ctx: &Context,
        owner: &FuncOp,
        op: Ptr<Operation>,
        escapes: bool,
    ) -> Self {
        let escapes = self.escapes() || escapes && !crate::exceptions::is_handled(ctx, op);
        if is_async(ctx, owner) {
            Failure::Rejects { escapes }
        } else {
            Failure::Throws { escapes }
        }
    }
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
pub enum Allocation {
    None,
    /// Single-step allocation where collection may occur at the compiled safe point preceding
    /// the operation.
    Atomic,
    /// Caller roots must remain published throughout the operation.
    Conservative,
}

/// Allocation includes hidden temporaries and exception construction inside helpers.
pub fn allocation(ctx: &Context, op: Ptr<Operation>) -> Allocation {
    op_cast::<dyn PrimitiveSemantics>(Operation::get_op_dyn(op, ctx).as_ref())
        .map_or(Allocation::None, |semantics| semantics.allocation(ctx))
}

pub fn allocates(ctx: &Context, op: Ptr<Operation>) -> bool {
    allocation(ctx, op) != Allocation::None
}

/// Whether a `ty` value may refer to a record, array or JSON object.
pub(crate) fn may_hold_heap(ctx: &Context, ty: TypeHandle) -> bool {
    let inner = crate::optional::present_type(ctx, ty);
    let inner_ref = inner.deref(ctx);
    if let Some(union) = inner_ref.downcast_ref::<crate::ValueUnionType>() {
        return may_hold_heap(ctx, union.variants());
    }
    if inner_ref.is::<crate::types::RecordType>()
        || inner_ref.is::<crate::types::ArrayType>()
        || inner_ref.is::<crate::types::JsonType>()
    {
        return true;
    }
    if let Some(variant) = inner_ref.downcast_ref::<crate::types::VariantType>() {
        return variant
            .cases()
            .iter()
            .filter_map(|(_, payload)| *payload)
            .any(|payload| may_hold_heap(ctx, payload));
    }
    false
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
            OperationKind::Absent(_) | OperationKind::Branch | OperationKind::PresenceTest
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

/// Fast transitive check for `Effects::may_change(Observed::Fields)` used by argument promotion,
/// avoiding SCC region analysis and unrelated effect bits.
pub(crate) fn may_change_fields(
    ctx: &Context,
    functions: &[FuncOp],
    mut visit_call: impl FnMut(usize, Ptr<Operation>, usize),
) -> Vec<bool> {
    let mut graph = CallGraph::new(ctx, functions);
    let mut changes = vec![false; functions.len()];
    for (index, function) in functions.iter().enumerate() {
        let mut writes = is_async(ctx, function);
        for (_, op) in crate::block_operations(ctx, function) {
            if let Some(call) = Operation::get_op::<crate::CallOp>(op, ctx) {
                if let Some(target) = graph.connect(index, &call.callee(ctx)) {
                    visit_call(index, op, target);
                } else {
                    writes = true;
                }
                continue;
            }
            if let Some(call) = Operation::get_op::<crate::AsyncCallOp>(op, ctx) {
                if let Some(target) = graph.connect(index, &call.callee(ctx)) {
                    visit_call(index, op, target);
                }
                writes = true;
                continue;
            }
            if writes {
                continue;
            }
            if Operation::is_op::<crate::FieldSetOp>(op, ctx)
                || crate::is_any::<(
                    crate::AwaitOp,
                    crate::ForwardOp,
                    crate::ForeignOp,
                    crate::ResourceOp,
                    crate::PromiseCombinatorOp,
                )>(ctx, op)
            {
                writes = true;
                continue;
            }
            let operation = op.deref(ctx);
            if operation.get_num_operands() == 0 {
                continue;
            }
            if let Some(intr) = Operation::get_op::<crate::IntrinsicOp>(op, ctx) {
                if intr.intrinsic(ctx).policy().effect != crate::intrinsics::ServiceEffect::Pure
                    && operation
                        .operands()
                        .any(|value| may_hold_heap(ctx, value.get_type(ctx)))
                {
                    writes = true;
                }
                continue;
            }
            let dynamic = Operation::get_op_dyn(op, ctx);
            let (kind, _, exc) = classify_op(ctx, dynamic.as_ref());
            if writes_operands_with(ctx, Some(dynamic.as_ref()), &operation, kind, exc.is_some()) {
                writes = true;
            }
        }
        changes[index] = writes;
    }
    for group in graph.callees_first() {
        let writes = group
            .nodes
            .iter()
            .any(|&i| changes[i] || graph.callees[i].iter().any(|&j| changes[j]));
        for i in group.nodes {
            changes[i] = writes;
        }
    }
    changes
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
    functions: &[FuncOp],
    mut visit: impl FnMut(usize, Ptr<Operation>, OperationKind, Option<usize>),
) -> Result<Vec<Effects>> {
    let mut graph = CallGraph::new(ctx, functions);
    let mut local = Vec::with_capacity(functions.len());
    let mut loop_calls = vec![Vec::new(); functions.len()];
    for (index, function) in functions.iter().enumerate() {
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
                    Some(i) => i.throws() && !i.bounded_buffer(ctx, op),
                    None => exc.is_some(),
                };
                // The raw ABI keeps the unwrap status even when a presence
                // proof removes the check and the need for a WIT error channel.
                if throws || Operation::is_op::<crate::UnwrapOp>(op, ctx) {
                    effects.failure = effects.failure.raised(ctx, function, op, throws);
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
                    effects.failure = effects.failure.raised(ctx, function, op, true);
                }
            }
        }
        local.push(effects);
    }
    for group in graph.callees_first() {
        let mut summary = Effects::default();
        for &i in &group.nodes {
            summary.include(local[i]);
            for &j in &graph.callees[i] {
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
