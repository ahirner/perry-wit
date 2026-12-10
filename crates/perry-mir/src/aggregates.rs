//! Bounded inlining, read-only argument promotion and scalar replacement.
//!
//! - [inline_leaves]: calls to small synchronous leaf functions take the callee's body, callees
//!   first, so a function left without calls is a leaf for its own callers in the same pass.
//!   Callees with zero remaining callers are removed unless exported.
//! - [DecomposeRecords]: a function-local record (accessed solely through
//!   `perry.field_get`/`perry.field_set`) becomes one local per field, which `mem2reg` promotes
//!   to SSA values.
use crate::{
    calls::{AsyncCallOp, CallOp, is_async, is_exported},
    control::{BrOp, ReturnOp},
    exceptions::CaughtOp,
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
        IRStatus,
        cloning::{IrMapping, clone_blocks_into},
        inserter::{Inserter, OpInsertionPoint},
        listener::DummyListener,
        match_rewrite::{MatchRewrite, MatchRewriter},
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::{ContainsLinkedList, LinkedList},
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{Typed, TypedHandle},
    value::Value,
};
use std::collections::{BTreeMap, HashMap, HashSet};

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
    let by_name: HashMap<_, _> = functions
        .iter()
        .map(|&f| (f.get_symbol_name(ctx), f))
        .collect();
    let roots = functions
        .iter()
        .filter_map(entry)
        .filter_map(|name| by_name.get(&name).copied());
    let active = crate::reachable(roots, |func| {
        block_operations(ctx, &func)
            .filter_map(|(_, op)| by_name.get(&crate::calls::callee(ctx, op)?).copied())
    });
    functions.retain(|func| active.contains(func));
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

/// A function that can be inlined: synchronous, at most [LIMIT] operations, calling nothing
/// (no calls, async calls, awaits, timers or WIT imports) and returning on some path, with its
/// size and whether an op of it may throw. A copy's op that throws leaves the caller with its
/// status, as the uncaught call did; a callee that never returns keeps its call, since the
/// code after the call would be unreachable.
fn is_leaf(ctx: &Context, function: &FuncOp) -> Option<(usize, bool)> {
    if is_async(ctx, function) {
        return None;
    }
    let mut size = 0;
    let mut returns = false;
    let mut throws = false;
    for (_, op) in block_operations(ctx, function) {
        size += 1;
        if size > LIMIT || op.deref(ctx).num_regions() != 0 {
            return None;
        }
        match OperationKind::classify(ctx, op) {
            OperationKind::Call { .. }
            | OperationKind::Await
            | OperationKind::Timer
            | OperationKind::PromisePending
            | OperationKind::PromiseSettle
            | OperationKind::Foreign(_) => return None,
            OperationKind::Return => returns = true,
            _ => {}
        }
        throws |= crate::intrinsics::may_throw(ctx, op);
    }
    returns.then_some((size, throws))
}

struct InlineTarget {
    function: FuncOp,
    calls: usize,
    inlined: usize,
    leaf: Option<(usize, bool)>,
}

/// Inline calls to small leaf functions as described in the module documentation. Callees come
/// before their callers, so a function whose calls all took their callee's body is a leaf by
/// the time its callers are visited, and a chain of calls inlines in one pass.
pub(crate) fn inline_leaves(root: Ptr<Operation>, ctx: &mut Context) -> IRStatus {
    let functions = functions(root, ctx);
    let mut targets: HashMap<_, _> = functions
        .iter()
        .map(|&function| {
            (
                function.get_symbol_name(ctx),
                InlineTarget {
                    function,
                    calls: 0,
                    inlined: 0,
                    leaf: None,
                },
            )
        })
        .collect();
    let mut status = IRStatus::Unchanged;
    for function in callees_first(ctx, &functions, &mut targets) {
        let name = function.get_symbol_name(ctx);
        let specialized = (function.get_operation().deref(ctx).attributes.0)
            .contains_key(&crate::facts::SPECIALIZATION);
        let mut budget = 256usize;
        // The calls are collected first: inlining one erases the throw check after it.
        let calls: Vec<_> = block_operations(ctx, &function)
            .filter_map(|(_, op)| Operation::get_op::<CallOp>(op, ctx))
            .collect();
        for call in calls {
            let callee = call.callee(ctx);
            let Some(target) = targets.get_mut(&callee) else {
                continue;
            };
            let Some((size, throws)) = target.leaf else {
                continue;
            };
            if specialized || callee == name {
                continue;
            }
            let call = call.get_operation();
            // A caught call of a leaf that may throw enters the call's handler from the copy's
            // throwing ops; one of a leaf that cannot throw has status 0.
            let caught = (call.deref(ctx).get_next())
                .is_some_and(|next| Operation::get_op::<CaughtOp>(next, ctx).is_some());
            let external = is_exported(ctx, &target.function)
                || crate::calls::is_specialized_entry(ctx, &target.function);
            let single = target.calls == 1 && !external;
            if (size > SMALL && !single) || size > budget {
                continue;
            }
            let handler = if caught && throws {
                let Some(handler) = inline_handler(ctx, call) else {
                    continue;
                };
                Some(handler)
            } else {
                None
            };
            budget -= size;
            crate::exceptions::clear_caught(ctx, call);
            inline_call(ctx, call, &target.function, handler);
            target.inlined += 1;
            status = IRStatus::Changed;
        }
        if let Some(target) = targets.get_mut(&name) {
            target.leaf = is_leaf(ctx, &function);
        }
    }
    for target in targets.into_values() {
        if target.inlined != 0
            && target.inlined == target.calls
            && !is_exported(ctx, &target.function)
            && !crate::calls::is_specialized_entry(ctx, &target.function)
        {
            Operation::erase(target.function.get_operation(), ctx);
        }
    }
    status
}

/// `functions` in an order where each comes after the functions it calls, except along a cycle.
fn callees_first(
    ctx: &Context,
    functions: &[FuncOp],
    targets: &mut HashMap<Identifier, InlineTarget>,
) -> Vec<FuncOp> {
    let mut order = Vec::with_capacity(functions.len());
    let mut seen = HashSet::new();
    let mut pending: Vec<(FuncOp, bool)> = functions.iter().rev().map(|&f| (f, false)).collect();
    while let Some((function, visited)) = pending.pop() {
        if visited {
            order.push(function);
        } else if seen.insert(function) {
            pending.push((function, true));
            for (_, op) in block_operations(ctx, &function) {
                if let Some(callee) = crate::calls::callee(ctx, op)
                    && let Some(target) = targets.get_mut(&callee)
                {
                    target.calls += 1;
                    if !seen.contains(&target.function) {
                        pending.push((target.function, false));
                    }
                }
            }
        }
    }
    order
}

/// Build the exceptional edge for an inlined call. Promoted caller locals travel with
/// the status to the original handler, including when the handler discards the status.
fn inline_handler(ctx: &mut Context, call: Ptr<Operation>) -> Option<Ptr<BasicBlock>> {
    let caught = Operation::get_op::<CaughtOp>(call.deref(ctx).get_next()?, ctx)?;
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
                        && !op
                            .deref(ctx)
                            .get_next()
                            .is_some_and(|next| Operation::get_op::<CaughtOp>(next, ctx).is_some())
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

/// The fields a record parameter is read through when all of its uses are `perry.field_get` reads.
fn read_only_fields(ctx: &Context, parameter: Value) -> Option<BTreeMap<String, FieldReads>> {
    let mut fields = BTreeMap::<_, FieldReads>::new();
    for use_ in parameter.uses(ctx) {
        let get = Operation::get_op::<FieldGetOp>(use_.user_op(), ctx)?;
        fields
            .entry(get.field(ctx))
            .and_modify(|field| field.others.push(get))
            .or_insert_with(|| FieldReads {
                first: get,
                others: Vec::new(),
            });
    }
    Some(fields)
}

/// Verified field projections for a read-only record parameter.
struct FieldReads {
    first: FieldGetOp,
    others: Vec<FieldGetOp>,
}

/// Promote a read-only record parameter of a synchronous, internal function into one
/// parameter per field read, rewriting callers to pass those fields at the call site.
/// Applies when the callee preserves all record fields and stays synchronous, enabling
/// caller-side scalar replacement via [DecomposeRecords].
pub(crate) fn promote_arguments(
    root: Ptr<Operation>,
    ctx: &mut Context,
    effects: &crate::facts::ProgramFacts,
) -> Result<IRStatus> {
    let functions = functions(root, ctx);
    // Direct call sites per callee; callees also called asynchronously are left alone.
    let mut sites: HashMap<Identifier, Vec<CallOp>> = HashMap::new();
    let mut async_callees: HashSet<Identifier> = HashSet::new();
    for function in &functions {
        for op in operations(ctx, function) {
            if let Some(call) = Operation::get_op::<CallOp>(op, ctx) {
                sites.entry(call.callee(ctx)).or_default().push(call);
            } else if let Some(call) = Operation::get_op::<AsyncCallOp>(op, ctx) {
                async_callees.insert(call.callee(ctx));
            }
        }
    }
    let mut status = IRStatus::Unchanged;
    for function in &functions {
        let name = function.get_symbol_name(ctx);
        if is_exported(ctx, function)
            || crate::calls::is_specialized_entry(ctx, function)
            || is_async(ctx, function)
            || effects
                .function_summary(ctx, function)?
                .effects
                .may_change(crate::effects::Observed::Fields)
            || async_callees.contains(&name)
        {
            continue;
        }
        let entry = function.get_entry_block(ctx);
        // Promote from the last parameter so earlier indices stay valid.
        let count = entry.deref(ctx).get_num_arguments();
        for index in (0..count).rev() {
            let parameter = entry.deref(ctx).get_argument(index);
            let is_record = parameter.get_type(ctx).deref(ctx).is::<RecordType>();
            if !is_record {
                continue;
            }
            let Some(fields) = read_only_fields(ctx, parameter) else {
                continue;
            };
            promote(
                ctx,
                function,
                index,
                &fields,
                sites.get_mut(&name).map_or(&mut [][..], Vec::as_mut_slice),
            )?;
            status = IRStatus::Changed;
        }
    }
    Ok(status)
}

/// Replace parameter `index` of `function` with one parameter per field in `fields`, at the
/// end, and rewrite `calls` to read those fields.
fn promote(
    ctx: &mut Context,
    function: &FuncOp,
    index: usize,
    fields: &BTreeMap<String, FieldReads>,
    calls: &mut [CallOp],
) -> Result<()> {
    let entry = function.get_entry_block(ctx);
    let mut rewriter = IRRewriter::<DummyListener>::default();
    // The callee: new parameters replace the reads.
    let first = entry.deref(ctx).get_num_arguments();
    for (offset, field) in fields.values().enumerate() {
        let ty = field.first.get_result(ctx).get_type(ctx);
        BasicBlock::insert_argument(entry, ctx, first + offset, ty);
        let value = entry.deref(ctx).get_argument(first + offset);
        for get in std::iter::once(&field.first).chain(&field.others) {
            rewriter.replace_operation_with_values(ctx, get.get_operation(), vec![value]);
        }
    }
    BasicBlock::remove_argument(entry, ctx, index);
    let arguments: Vec<_> = entry
        .deref(ctx)
        .arguments()
        .map(|argument| argument.get_type(ctx))
        .collect();
    let results = TypedHandle::<FunctionType>::from_handle(function.get_type(ctx), ctx)?
        .deref(ctx)
        .res_types();
    let ty = FunctionType::get(ctx, arguments, results);
    function.set_attr_builtin_func_type(ctx, TypeAttr::new(ty.into()));
    // The callers read the fields at the call.
    for site in calls {
        let call = site.get_operation();
        let callee = site.callee(ctx);
        let mut operands: Vec<Value> = call.deref(ctx).operands().collect();
        let record = operands.remove(index);
        for field in fields.keys() {
            let get = FieldGetOp::new(ctx, record, field.clone())?;
            get.get_operation().insert_before(ctx, call);
            operands.push(get.get_result(ctx));
        }
        let results: Vec<_> = call
            .deref(ctx)
            .results()
            .map(|result| result.get_type(ctx))
            .collect();
        let replacement = CallOp::new(ctx, callee, operands, results);
        replacement.get_operation().insert_before(ctx, call);
        rewriter.replace_operation(ctx, call, replacement.get_operation());
        *site = replacement;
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
        let mut slots = HashMap::with_capacity(fields.len());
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
