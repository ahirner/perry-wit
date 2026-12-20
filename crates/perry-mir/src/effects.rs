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
    let unmodelled = match kind {
        OperationKind::Intrinsic(intrinsic) => {
            intrinsic.policy().effect != crate::intrinsics::ServiceEffect::Pure
        }
        OperationKind::Unknown => {
            crate::semantics::exception(ctx, op).is_none() && observable(ctx, op)
        }
        _ => false,
    };
    unmodelled
        && op
            .deref(ctx)
            .operands()
            .any(|value| may_hold_heap(ctx, value.get_type(ctx)))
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
        let cyclic_blocks: pliron::utils::table::HSet<_> =
            sccs_in_topological_order(ctx, &function.get_region(ctx))
                .into_iter()
                .filter(|component| component.is_cyclic)
                .flat_map(|component| component.nodes)
                .collect();
        for (block, op) in crate::block_operations(ctx, function) {
            let kind = OperationKind::classify(ctx, op);
            let call = matches!(kind, OperationKind::Call { .. });
            let target = if call {
                crate::calls::callee(ctx, op).and_then(|name| graph.connect(index, &name))
            } else {
                None
            };
            visit(index, op, kind, target);
            let allocation = allocation(ctx, op);
            let intrinsic = match kind {
                OperationKind::Intrinsic(i) => Some(i),
                _ => None,
            };
            let async_call = kind == OperationKind::Call { asynchronous: true };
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
                        Operation::get_op_dyn(op, ctx).loc(ctx),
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
            let opaque_write = writes_operands(ctx, op, kind);
            effects.writes_operands |= opaque_write;
            let operation = op.deref(ctx);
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
                let throws = crate::intrinsics::may_throw(ctx, op);
                // The raw ABI keeps the unwrap status even when a presence
                // proof removes the check and the need for a WIT error channel.
                if throws || Operation::is_op::<crate::UnwrapOp>(op, ctx) {
                    effects.failure = effects.failure.raised(ctx, function, op, throws);
                }
            }
            let allocates = allocation != Allocation::None || async_call;
            effects.allocates |= allocates;
            if cyclic_blocks.contains(&block) {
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
