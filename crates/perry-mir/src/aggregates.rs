//! Bounded inlining, read-only argument promotion and scalar replacement.
//!
//! - [inline_leaves]: calls to small synchronous leaf functions take the callee's body, callees
//!   first, so a function left without calls is a leaf for its own callers in the same pass.
//!   Callees with zero remaining callers are removed unless exported.
//! - [DecomposeRecords]: a function-local record (accessed solely through
//!   `perry.field_get`/`perry.field_set`) becomes one local per field, which `mem2reg` promotes
//!   to SSA values.
use crate::{
    calls::{CallOp, is_async, is_exported},
    control::{BrOp, ReturnOp},
    exceptions::{CaughtOp, caught},
    heap::{AllocOp, FieldGetOp, FieldSetOp},
    locals::{LoadOp, LocalOp, StoreOp},
    semantics::OperationKind,
    types::RecordType,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::TypeAttr,
        op_interfaces::{
            BranchOpInterface, OneRegionInterface, OneResultInterface, SymbolOpInterface,
        },
        ops::FuncOp,
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::{Context, Ptr},
    identifier::Identifier,
    irbuild::{
        cloning::{IrMapping, clone_blocks_into},
        inserter::{Inserter, OpInsertionPoint},
        listener::DummyListener,
        match_rewrite::{MatchRewrite, MatchRewriter},
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::{ContainsLinkedList, LinkedList},
    op::{Op, op_cast},
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    utils::table::HMap,
    value::Value,
};
use std::collections::BTreeMap;

/// Callees with at most this many operations are inlined at every call site. Larger leaf
/// functions are inlined only when they have a single caller and are private to the module.
const SMALL: usize = 25;
/// No callee above this size is inlined.
const LIMIT: usize = 64;

pub use pliron_control::functions;

/// Functions reachable from the selected implementation names, in declaration order.
pub fn reachable_functions(
    ctx: &Context,
    module: Ptr<Operation>,
    entry: impl FnMut(&FuncOp) -> Option<Identifier>,
) -> Vec<FuncOp> {
    let mut functions = functions(module, ctx);
    let roots = functions.iter().filter_map(entry).collect();
    let active = pliron_control::reachable_symbols(ctx, &functions, roots);
    functions.retain(|func| active.contains(&func.get_symbol_name(ctx)));
    functions
}

pub fn block_operations<'c>(
    ctx: &'c Context,
    function: &FuncOp,
) -> impl Iterator<Item = (Ptr<BasicBlock>, Ptr<Operation>)> + use<'c> {
    function
        .get_region(ctx)
        .iter(ctx)
        .flat_map(move |block| block.iter(ctx).map(move |op| (block, op)))
}

pub fn operations(ctx: &Context, function: &FuncOp) -> Vec<Ptr<Operation>> {
    block_operations(ctx, function).map(|(_, op)| op).collect()
}

pub fn function_values<C: Default + Extend<Value>>(ctx: &Context, function: &FuncOp) -> C {
    let mut values = C::default();
    for block in function.get_region(ctx).deref(ctx).iter(ctx) {
        let block = block.deref(ctx);
        values.extend(block.arguments());
        for op in block.iter(ctx) {
            values.extend(op.deref(ctx).results());
        }
    }
    values
}

pub(crate) struct InlineBody {
    calls: Vec<(Identifier, Option<Ptr<Operation>>)>,
    leaf: Option<(usize, bool)>,
}

impl InlineBody {
    pub(crate) fn new(ctx: &Context, function: FuncOp) -> Self {
        let mut calls = Vec::new();
        let mut candidate = !is_async(ctx, &function);
        let mut returns = false;
        let mut throws = false;
        let mut size = 0;
        for (_, op) in block_operations(ctx, &function) {
            if let Some(name) = crate::calls::callee(ctx, op) {
                calls.push((name, Operation::is_op::<CallOp>(op, ctx).then_some(op)));
                candidate = false;
            }
            if !candidate {
                continue;
            }
            size += 1;
            candidate = size <= LIMIT && op.deref(ctx).num_regions() == 0;
            let dynamic = Operation::get_op_dyn(op, ctx);
            if let Some(semantics) =
                op_cast::<dyn crate::semantics::PrimitiveSemantics>(dynamic.as_ref())
            {
                let kind = semantics.kind(ctx);
                match kind {
                    OperationKind::Await
                    | OperationKind::Timer
                    | OperationKind::PromisePending
                    | OperationKind::PromiseSettle(_)
                    | OperationKind::Foreign(_) => candidate = false,
                    OperationKind::Return => returns = true,
                    _ => {}
                }
                throws |= match kind {
                    OperationKind::Intrinsic(i) => i.throws_at(ctx, op),
                    _ => semantics.exception(ctx).is_some(),
                };
            }
        }
        // Without a return the caller's continuation would become unreachable.
        Self {
            calls,
            leaf: (candidate && returns).then_some((size, throws)),
        }
    }
}

#[derive(Clone, Default)]
struct InlineTarget {
    calls: usize,
    inlined: usize,
    leaf: Option<(usize, bool)>,
}

/// Count synchronous and asynchronous users together. Only calls in the former
/// group can be replaced. A callee can become a leaf during this same sweep.
pub(crate) fn inline_leaves(root: Ptr<Operation>, ctx: &mut crate::pipeline::Edits) {
    let functions = functions(root, ctx);
    let mut graph = crate::calls::CallGraph::new(ctx, &functions);
    let mut targets = vec![InlineTarget::default(); functions.len()];
    let mut sites = vec![Vec::new(); functions.len()];
    for (from, function) in functions.iter().enumerate() {
        let body = ctx.summary(*function);
        for (callee, call) in &body.calls {
            if let Some(to) = graph.connect(from, callee) {
                targets[to].calls += 1;
                if let Some(op) = *call {
                    sites[from].push((op, to));
                }
            }
        }
    }
    for from in graph.callees_first().flat_map(|group| group.nodes) {
        let function = functions[from];
        let specialized = (function.get_operation().deref(ctx).attributes.0)
            .contains_key(&crate::facts::SPECIALIZATION);
        let mut budget = 256usize;
        for &(call, to) in &sites[from] {
            let target = &mut targets[to];
            let Some((size, throws)) = target.leaf else {
                continue;
            };
            if specialized
                || size > budget
                || size > SMALL && (target.calls != 1 || !private(ctx, &functions[to]))
            {
                continue;
            }
            // Only throwing leaves need to route copied operations to the caller's handler.
            let handler = if let Some(status) = caught(ctx, call).filter(|_| throws) {
                let Some(handler) = inline_handler(ctx, function, call, status) else {
                    continue;
                };
                Some(handler)
            } else {
                None
            };
            budget -= size;
            let ctx = ctx.edit(function);
            crate::exceptions::clear_caught(ctx, call);
            inline_call(ctx, call, &functions[to], handler);
            target.inlined += 1;
        }
        targets[from].leaf = ctx.summary(function).leaf;
    }
    for (target, function) in targets.into_iter().zip(functions) {
        if target.inlined != 0 && target.inlined == target.calls && private(ctx, &function) {
            ctx.erase(function);
        }
    }
}

fn private(ctx: &Context, function: &FuncOp) -> bool {
    !is_exported(ctx, function) && !crate::calls::is_specialized_entry(ctx, function)
}

/// Build the exceptional edge for an inlined call. Promoted caller locals travel with
/// the status to the original handler, including when the handler discards the status.
fn inline_handler(
    ctx: &mut crate::pipeline::Edits,
    function: FuncOp,
    call: Ptr<Operation>,
    caught: CaughtOp,
) -> Option<Ptr<BasicBlock>> {
    let block = call.deref(ctx).get_parent_block()?;
    let check = block.deref(ctx).get_terminator(ctx)?;
    let branch = Operation::get_op::<crate::control::CondBrOp>(check, ctx)?;
    let compare = caught
        .get_operation()
        .deref(ctx)
        .get_next()?
        .deref(ctx)
        .get_next()?;
    let read = |user: Ptr<Operation>| user == compare || user == branch.get_operation();
    let status = caught.get_result(ctx);
    if check.deref(ctx).get_operand(0).defining_op() != Some(compare)
        || !status.uses(ctx).iter().all(|use_| read(use_.user_op()))
    {
        return None;
    }
    let target = check.deref(ctx).get_successor(0);
    let mut operands = branch.successor_operands(ctx, 0);
    if operands == [status] {
        return Some(target);
    }
    // A copy can forward caller values available before the call or the status of its
    // own throwing operation. A value computed after the call still needs the original check.
    if std::iter::successors(Some(call), |op| op.deref(ctx).get_next()).any(|op| {
        op.deref(ctx)
            .results()
            .any(|v| v != status && operands.contains(&v))
    }) {
        return None;
    }
    let ctx = ctx.edit(function);
    let entry = BasicBlock::new(ctx, None, vec![status.get_type(ctx)]);
    entry.insert_before(ctx, target);
    let incoming = entry.deref(ctx).get_argument(0);
    for value in &mut operands {
        if *value == status {
            *value = incoming;
        }
    }
    BrOp::new(ctx, target, operands)
        .get_operation()
        .insert_at_back(entry, ctx);
    Some(entry)
}

/// Replace `call` with a copy of `callee`'s body: the caller's block is split after the
/// call, the copy is entered with the call's operands, and its returns branch to the
/// continuation with their values. Within a `try`, each op of the copy that may throw is
/// checked as the call was, entering `handler` with its status, and so is a rethrow.
fn inline_call(
    ctx: &mut Context,
    call: Ptr<Operation>,
    callee: &FuncOp,
    handler: Option<Ptr<BasicBlock>>,
) {
    let block = call.deref(ctx).get_parent_block().expect("call in a block");
    let region = block
        .deref(ctx)
        .get_parent_region()
        .expect("block in a region");
    let mut rewriter = IRRewriter::<DummyListener>::default();
    let continuation =
        rewriter.split_block(ctx, block, OpInsertionPoint::AfterOperation(call), None);
    let results: Vec<Value> = call.deref(ctx).results().collect();
    for (index, result) in results.iter().enumerate() {
        let ty = result.get_type(ctx);
        BasicBlock::insert_argument(continuation, ctx, index, ty);
        let argument = continuation.deref(ctx).get_argument(index);
        result.replace_all_uses_with(ctx, &argument);
    }
    let body: Vec<Ptr<BasicBlock>> = callee.get_region(ctx).deref(ctx).iter(ctx).collect();
    let mut mapper = IrMapping::new();
    clone_blocks_into(&body, region, ctx, &mut rewriter, &mut mapper);
    let entry = mapper
        .lookup_block(body[0])
        .expect("the callee's entry is cloned");
    // The copy's returns continue after the call; within a `try`, its rethrows enter the handler.
    let copies: Vec<Ptr<BasicBlock>> = (body.iter())
        .filter_map(|&block| mapper.lookup_block(block))
        .collect();
    for &block in &copies {
        let Some(terminator) = block.deref(ctx).get_terminator(ctx) else {
            continue;
        };
        let values: Vec<Value> = terminator.deref(ctx).operands().collect();
        let branch = if Operation::get_op::<ReturnOp>(terminator, ctx).is_some() {
            BrOp::new(ctx, continuation, values)
        } else if let (Some(handler), Some(_)) = (
            handler,
            Operation::get_op::<crate::exceptions::RethrowOp>(terminator, ctx),
        ) {
            BrOp::new(ctx, handler, values)
        } else {
            continue;
        };
        branch.get_operation().insert_before(ctx, terminator);
        Operation::erase(terminator, ctx);
    }
    if let Some(handler) = handler {
        for block in copies {
            // A raise's status reaches the handler through the rethrow that follows it.
            let throwing: Vec<Ptr<Operation>> = (block.deref(ctx).iter(ctx))
                .filter(|&op| {
                    crate::intrinsics::may_throw(ctx, op)
                        && Operation::get_op::<crate::exceptions::RaiseOp>(op, ctx).is_none()
                        && caught(ctx, op).is_none()
                })
                .collect();
            for op in throwing {
                let Some(block) = op.deref(ctx).get_parent_block() else {
                    continue;
                };
                let rest =
                    rewriter.split_block(ctx, block, OpInsertionPoint::AfterOperation(op), None);
                crate::exceptions::branch_on_throw(ctx, block, handler, rest);
            }
        }
    }
    let arguments: Vec<Value> = call.deref(ctx).operands().collect();
    let enter = BrOp::new(ctx, entry, arguments).get_operation();
    enter.insert_after(ctx, call);
    Operation::erase(call, ctx);
}

fn read_only_fields(ctx: &Context, parameter: Value) -> Option<BTreeMap<String, FieldReads>> {
    let mut fields = BTreeMap::new();
    for usage in parameter.uses(ctx) {
        let op = usage.user_op();
        let get = Operation::get_op::<FieldGetOp>(op, ctx)?;
        fields
            .entry(get.field(ctx))
            .or_insert_with(|| FieldReads {
                ty: get.get_result(ctx).get_type(ctx),
                reads: Vec::new(),
            })
            .reads
            .push(op);
    }
    Some(fields)
}

struct FieldReads {
    ty: TypeHandle,
    reads: Vec<Ptr<Operation>>,
}

/// Promote a read-only record parameter of a synchronous, internal function into one
/// parameter per field read, rewriting callers to pass those fields at the call site.
/// Applies when the callee preserves all record fields and stays synchronous, enabling
/// caller-side scalar replacement via [DecomposeRecords].
pub(crate) fn promote_arguments(
    root: Ptr<Operation>,
    ctx: &mut crate::pipeline::Edits,
) -> Result<()> {
    let functions = functions(root, ctx);
    // One asynchronous call rules out promotion for this callee.
    let mut sites: Vec<Option<Vec<(FuncOp, CallOp)>>> = vec![Some(Vec::new()); functions.len()];
    let effects = crate::effects::prepare(ctx, &functions, |from, op, _, target| {
        let Some(id) = target else { return };
        if let Some(call) = Operation::get_op::<CallOp>(op, ctx) {
            if let Some(row) = &mut sites[id] {
                row.push((functions[from], call));
            }
        } else {
            sites[id] = None;
        }
    })?;
    for ((&function, effects), row) in functions.iter().zip(effects).zip(sites) {
        let Some(calls) = row else { continue };
        if !private(ctx, &function) || effects.may_change(crate::effects::Observed::Fields) {
            continue;
        }
        let entry = function.get_entry_block(ctx);
        let mut promoted = false;
        let mut rewriter = IRRewriter::<DummyListener>::default();
        // Removing arguments in reverse leaves the remaining indices stable at every call.
        let count = entry.deref(ctx).get_num_arguments();
        for index in (0..count).rev() {
            let parameter = entry.deref(ctx).get_argument(index);
            if !parameter.get_type(ctx).deref(ctx).is::<RecordType>() {
                continue;
            }
            let Some(fields) = read_only_fields(ctx, parameter) else {
                continue;
            };
            {
                let ctx = ctx.edit(function);
                for field in fields.values() {
                    let position = BasicBlock::push_argument(entry, ctx, field.ty);
                    let value = entry.deref(ctx).get_argument(position);
                    for &op in &field.reads {
                        rewriter.replace_operation_with_values(ctx, op, vec![value]);
                    }
                }
                BasicBlock::remove_argument(entry, ctx, index);
            }
            for &(caller, site) in &calls {
                let ctx = ctx.edit(caller);
                let call = site.get_operation();
                let record = Operation::remove_operand(call, ctx, index);
                for field in fields.keys() {
                    let get = FieldGetOp::new(ctx, record, field.clone())?;
                    get.get_operation().insert_before(ctx, call);
                    Operation::push_operand(call, ctx, get.get_result(ctx));
                }
            }
            promoted = true;
        }
        if promoted {
            let ctx = ctx.edit(function);
            let arguments = entry
                .deref(ctx)
                .arguments()
                .map(|argument| argument.get_type(ctx))
                .collect();
            let results = function.get_type(ctx).deref(ctx).res_types();
            let ty = FunctionType::get(ctx, arguments, results);
            function.set_attr_builtin_func_type(ctx, TypeAttr::new(ty.into()));
        }
    }
    Ok(())
}

/// Split a record into local field slots when all uses are direct field reads and writes.
/// Entry slots combined with stores at the original allocation site preserve per-iteration
/// initialization. A subsequent `mem2reg` pass promotes the slots and inserts control-flow joins.
pub(crate) struct DecomposeRecords;

impl MatchRewrite for DecomposeRecords {
    fn r#match(&mut self, ctx: &Context, op: Ptr<Operation>) -> bool {
        let Some(allocation) = Operation::get_op::<AllocOp>(op, ctx) else {
            return false;
        };
        allocation.get_result(ctx).uses(ctx).iter().all(|usage| {
            usage.find_index(ctx) == 0
                && (Operation::get_op::<FieldGetOp>(usage.user_op(), ctx).is_some()
                    || Operation::get_op::<FieldSetOp>(usage.user_op(), ctx).is_some()
                    || Operation::get_op::<crate::IntrinsicOp>(usage.user_op(), ctx).is_some_and(
                        |intr| matches!(intr.intrinsic(ctx), crate::Intrinsic::JsonSpread),
                    ))
        })
    }

    fn rewrite(
        &mut self,
        ctx: &mut Context,
        rewriter: &mut MatchRewriter,
        op: Ptr<Operation>,
    ) -> Result<()> {
        if !self.r#match(ctx, op) {
            return Ok(());
        }
        let allocation = Operation::get_op::<AllocOp>(op, ctx).expect("matched allocation");
        let function = Operation::get_op::<FuncOp>(
            op.deref(ctx)
                .get_parent_op(ctx)
                .expect("allocation in function"),
            ctx,
        )
        .expect("MIR function");
        let reference = allocation.get_result(ctx);
        let uses = reference.uses(ctx);
        let record = TypedHandle::<RecordType>::from_handle(reference.get_type(ctx), ctx)?;
        let fields = record.deref(ctx).fields()?.to_vec();
        let initial: Vec<_> = allocation.get_operation().deref(ctx).operands().collect();
        let mut slots = HMap::with_capacity(fields.len());
        let mut ordered_slots = Vec::with_capacity(fields.len());
        rewriter.set_insertion_point_to_block_start(function.get_entry_block(ctx));
        for (name, ty) in fields {
            let slot = LocalOp::new(ctx, ty);
            rewriter.insert_op(ctx, &slot);
            let slot_val = slot.get_result(ctx);
            ordered_slots.push(slot_val);
            slots.insert(name, slot_val);
        }
        rewriter.set_insertion_point_before_operation(allocation.get_operation());
        for (slot, value) in ordered_slots.into_iter().zip(initial) {
            let store = StoreOp::new(ctx, slot, value);
            rewriter.insert_op(ctx, &store);
        }
        for use_ in uses {
            let op = use_.user_op();
            rewriter.set_insertion_point_before_operation(op);
            if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) {
                let load = LoadOp::new(ctx, slots[&get.field(ctx)])?;
                rewriter.insert_op(ctx, &load);
                rewriter.replace_operation(ctx, op, load.get_operation());
            } else if let Some(set) = Operation::get_op::<FieldSetOp>(op, ctx) {
                let value = op.deref(ctx).get_operand(1);
                let store = StoreOp::new(ctx, slots[&set.field(ctx)], value);
                rewriter.insert_op(ctx, &store);
                rewriter.replace_operation(ctx, op, store.get_operation());
            } else {
                rewriter.erase_operation(ctx, op);
            }
        }
        rewriter.erase_operation(ctx, allocation.get_operation());
        Ok(())
    }
}
