//! Splitting oversized functions.
//!
//! A Wasm engine compiles each function as one unit, in time and memory superlinear in its size,
//! so a module's largest functions bound its compilation. A function above [LIMIT] operations
//! gives parts to new functions until at most [TARGET] remain. A part is a dominator subtree,
//! which control enters only at its root, or a group of the subtrees a branch table selects, and
//! control leaves it only by returning, only to one block outside it, or only to blocks whose
//! arguments are scalars. Its values reach such a block only through the block's arguments, so
//! the part returns the function's results, the block's arguments, or the index of the block to
//! continue at with a slot for each argument of each block (zero where unused), and its root
//! becomes `return call part(…)`, `br exit(call part(…))` or a table branch on the call, passing
//! the root's block arguments and the values the part uses from before it. Long blocks are first
//! cut into chains, so straight-line code divides too.
//!
//! Parts neither await nor call asynchronously, so they stay synchronous. A throw inside one
//! leaves both functions with its status as before; inside a `try`, its edges to a handler that
//! takes only the status rethrow it instead, and the call observes it to branch there.
use crate::{
    aggregates::{functions, operations},
    attrs::CompareKind,
    calls::{CallOp, is_atomic_construction},
    control::{BrOp, BrTableOp, CondBrOp, ReturnOp},
    exceptions::{CaughtOp, RaiseOp, RethrowOp},
    locals::LocalOp,
    scalar::CompareOp,
    semantics::OperationKind,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::FPDoubleAttr,
        op_interfaces::{
            BranchOpInterface, OneRegionInterface, OneResultInterface, SymbolOpInterface,
        },
        ops::{ConstantOp, FuncOp},
        type_interfaces::FunctionTypeInterface,
        types::{FP64Type, FunctionType, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    identifier::{Identifier, Legaliser},
    irbuild::{
        IRStatus,
        cloning::{IrMapping, clone_blocks_into, clone_operation},
        inserter::OpInsertionPoint,
        listener::DummyListener,
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::ContainsLinkedList,
    op::{Op, op_cast},
    operation::Operation,
    pass::PassResult,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use std::collections::{HashMap, HashSet};

/// Functions above this many operations are split.
const LIMIT: usize = 1536;
/// Parts are outlined while a dominator subtree keeps more than this many operations.
const TARGET: usize = 1024;
/// Smaller parts stay inline.
const MINIMUM: usize = 64;
/// At most this many values cross into a part.
const ARGUMENTS: usize = 128;
/// Longer blocks are cut into a chain of blocks this long, which parts can then divide.
const PIECE: usize = 256;

/// Outline the largest parts of every oversized function.
pub(crate) fn split_functions(
    root: Ptr<Operation>,
    ctx: &mut Context,
    _: &mut pliron::pass::AnalysisManager,
) -> Result<PassResult> {
    let mut result = PassResult::default();
    for function in functions(root, ctx) {
        if is_atomic_construction(ctx, &function) || operations(ctx, &function).len() <= LIMIT {
            continue;
        }
        if split(ctx, &function)? {
            result.ir_changed = IRStatus::Changed;
        }
    }
    Ok(result)
}

/// A function's reachable blocks in reverse post-order, with their dominator tree.
struct Tree {
    blocks: Vec<Ptr<BasicBlock>>,
    index: HashMap<Ptr<BasicBlock>, usize>,
    idom: Vec<usize>,
    children: Vec<Vec<usize>>,
    /// Preorder number in the dominator tree, deeper blocks after their dominators.
    preorder: Vec<usize>,
    /// The blocks control leaves each subtree for, sorted (none if too many), and whether it
    /// returns from inside it.
    exits: Vec<Option<Vec<usize>>>,
    returns: Vec<bool>,
    /// Blocks with only scalar arguments, which a part can continue at by index.
    scalar: Vec<bool>,
    /// Exception handlers: blocks whose one argument every edge passes from a [CaughtOp] or a
    /// [RaiseOp].
    handler: Vec<bool>,
}

/// Where control leaves a subtree other than by returning or throwing: nowhere, one block, or
/// several blocks with scalar arguments.
#[derive(Clone, PartialEq, Eq)]
enum Exit {
    Closed,
    To(usize),
    Select(Vec<usize>),
}

/// How control leaves a subtree: its exit, and the exception handler it branches to, if any.
#[derive(Clone, PartialEq, Eq)]
struct Leave {
    exit: Exit,
    handler: Option<usize>,
}

/// The distinct blocks outside a subtree that control reaches from inside it; more than this
/// many count as too many to outline the subtree, or any enclosing one.
const EXITS: usize = 8;

/// Reverse post-order number of a block whose immediate dominator is not yet known.
const UNKNOWN: usize = usize::MAX;

impl Tree {
    fn of(ctx: &Context, function: &FuncOp) -> Self {
        let entry = function.get_entry_block(ctx);
        let mut post = Vec::new();
        let mut seen = HashSet::from([entry]);
        let mut stack = vec![(entry, 0)];
        while let Some((block, next)) = stack.pop() {
            let successors: Vec<_> = terminator_successors(ctx, block);
            if let Some(&successor) = successors.get(next) {
                stack.push((block, next + 1));
                if seen.insert(successor) {
                    stack.push((successor, 0));
                }
            } else {
                post.push(block);
            }
        }
        post.reverse();
        let blocks = post;
        let index: HashMap<_, _> = blocks.iter().enumerate().map(|(i, &b)| (b, i)).collect();
        let successors: Vec<Vec<usize>> = blocks
            .iter()
            .map(|&block| {
                terminator_successors(ctx, block)
                    .iter()
                    .filter_map(|successor| index.get(successor).copied())
                    .collect()
            })
            .collect();
        let mut predecessors = vec![Vec::new(); blocks.len()];
        for (block, targets) in successors.iter().enumerate() {
            for &target in targets {
                predecessors[target].push(block);
            }
        }
        // Cooper, Harvey and Kennedy's iteration over reverse post-order numbers: every
        // block after the entry has a predecessor before it, so each round resolves it.
        let mut idom = vec![UNKNOWN; blocks.len()];
        idom[0] = 0;
        let mut changed = true;
        while changed {
            changed = false;
            for block in 1..blocks.len() {
                let dominator = predecessors[block]
                    .iter()
                    .copied()
                    .filter(|&p| idom[p] != UNKNOWN)
                    .reduce(|d, p| intersect(&idom, d, p));
                if let Some(dominator) = dominator
                    && idom[block] != dominator
                {
                    idom[block] = dominator;
                    changed = true;
                }
            }
        }
        let mut children = vec![Vec::new(); blocks.len()];
        for (block, &dominator) in idom.iter().enumerate().skip(1) {
            children[dominator].push(block);
        }
        let mut preorder = vec![0; blocks.len()];
        let mut span = vec![1; blocks.len()];
        let mut order = Vec::with_capacity(blocks.len());
        let mut stack = vec![0];
        while let Some(block) = stack.pop() {
            preorder[block] = order.len();
            order.push(block);
            stack.extend(children[block].iter().rev());
        }
        for &block in order.iter().rev() {
            span[block] += children[block].iter().map(|&c| span[c]).sum::<usize>();
        }
        // A block lies in the subtree of `root` exactly when its preorder number is in the
        // subtree's interval.
        let inside = |root: usize, block: usize| {
            (preorder[root]..preorder[root] + span[root]).contains(&preorder[block])
        };
        let mut exits: Vec<Option<Vec<usize>>> = vec![Some(Vec::new()); blocks.len()];
        let mut returns: Vec<bool> = blocks
            .iter()
            .map(|&block| {
                block
                    .deref(ctx)
                    .get_terminator(ctx)
                    .is_some_and(|terminator| {
                        Operation::get_op::<ReturnOp>(terminator, ctx).is_some()
                    })
            })
            .collect();
        for &block in order.iter().rev() {
            let mut joined: Option<Vec<usize>> = Some(successors[block].clone());
            for &child in &children[block] {
                returns[block] |= returns[child];
                joined = joined.zip(exits[child].clone()).map(|(mut all, more)| {
                    all.extend(more);
                    all
                });
            }
            exits[block] = joined.and_then(|mut all| {
                all.retain(|&target| !inside(block, target));
                all.sort_unstable();
                all.dedup();
                (all.len() <= EXITS).then_some(all)
            });
        }
        let scalar = blocks
            .iter()
            .map(|&block| {
                block
                    .deref(ctx)
                    .arguments()
                    .all(|argument| is_scalar(ctx, argument.get_type(ctx)))
            })
            .collect();
        let handler = blocks.iter().map(|&block| catches(ctx, block)).collect();
        Self {
            blocks,
            index,
            idom,
            children,
            preorder,
            exits,
            returns,
            scalar,
            handler,
        }
    }

    /// Where control leaves the subtree of `root`, if it leaves only by returning or only to
    /// one block.
    fn outcome(&self, root: usize) -> Option<Leave> {
        let (handlers, targets): (Vec<usize>, Vec<usize>) = self.exits[root]
            .as_deref()?
            .iter()
            .partition(|&&target| self.handler[target]);
        let handler = match handlers[..] {
            [] => None,
            [handler] => Some(handler),
            _ => return None,
        };
        let exit = match targets[..] {
            [] => Exit::Closed,
            _ if self.returns[root] => return None,
            [target] => Exit::To(target),
            _ if targets.iter().all(|&target| self.scalar[target]) => Exit::Select(targets),
            _ => return None,
        };
        Some(Leave { exit, handler })
    }

    fn pointers(&self, blocks: &[usize]) -> Vec<Ptr<BasicBlock>> {
        blocks.iter().map(|&block| self.blocks[block]).collect()
    }

    /// `root` and the blocks it dominates.
    fn subtree(&self, root: usize) -> Vec<usize> {
        let mut blocks = Vec::new();
        let mut stack = vec![root];
        while let Some(block) = stack.pop() {
            blocks.push(block);
            stack.extend(self.children[block].iter().rev());
        }
        blocks
    }
}

/// The nearest common dominator of two blocks whose dominators are known.
fn intersect(idom: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while a > b {
            a = idom[a];
        }
        while b > a {
            b = idom[b];
        }
    }
    a
}

/// Whether `block` takes one argument, which every edge to it passes from a [CaughtOp] or a
/// [RaiseOp]: an exception status with its exception pending.
fn catches(ctx: &Context, block: Ptr<BasicBlock>) -> bool {
    if block.deref(ctx).arguments().count() != 1 {
        return false;
    }
    let sources: Vec<Ptr<Operation>> = block
        .uses(ctx)
        .into_iter()
        .map(|edge| edge.user_op())
        .collect();
    !sources.is_empty()
        && sources.into_iter().all(|source| {
            let dynamic = Operation::get_op_dyn(source, ctx);
            let Some(branch) = op_cast::<dyn BranchOpInterface>(&*dynamic) else {
                return false;
            };
            let successors: Vec<_> = source.deref(ctx).successors().collect();
            successors
                .into_iter()
                .enumerate()
                .filter(|&(_, successor)| successor == block)
                .all(|(arm, _)| {
                    branch
                        .successor_operands(ctx, arm)
                        .first()
                        .and_then(Value::defining_op)
                        .is_some_and(|op| {
                            Operation::get_op::<CaughtOp>(op, ctx).is_some()
                                || Operation::get_op::<RaiseOp>(op, ctx).is_some()
                        })
                })
        })
}

/// Whether a value of type `ty` has a zero to fill a slot with: `f64` or a signless integer.
fn is_scalar(ctx: &Context, ty: TypeHandle) -> bool {
    ty.deref(ctx).is::<FP64Type>()
        || TypedHandle::<IntegerType>::from_handle(ty, ctx)
            .is_ok_and(|integer| integer.deref(ctx).signedness() == Signedness::Signless)
}

/// The zero of a scalar type.
fn zero(ctx: &mut Context, ty: TypeHandle) -> ConstantOp {
    match TypedHandle::<IntegerType>::from_handle(ty, ctx) {
        Ok(integer) => {
            let width = integer.deref(ctx).width();
            crate::integer_constant(ctx, width, 0)
        }
        Err(_) => ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(0.0))),
    }
}

fn arguments_types(ctx: &Context, block: Ptr<BasicBlock>) -> Vec<TypeHandle> {
    block
        .deref(ctx)
        .arguments()
        .map(|argument| argument.get_type(ctx))
        .collect()
}

fn terminator_successors(ctx: &Context, block: Ptr<BasicBlock>) -> Vec<Ptr<BasicBlock>> {
    block
        .deref(ctx)
        .get_terminator(ctx)
        .map(|terminator| terminator.deref(ctx).successors().collect())
        .unwrap_or_default()
}

/// A region to outline: a subtree at its root, or subtrees a branch table selects, which the new
/// function selects among with its own table; with where control leaves them.
enum Part {
    Tail(usize, Leave),
    Arms {
        table: usize,
        arms: Vec<usize>,
        leave: Leave,
    },
}

impl Part {
    fn first(&self) -> usize {
        match self {
            Self::Tail(root, _) => *root,
            Self::Arms { arms, .. } => arms[0],
        }
    }

    fn roots(&self) -> &[usize] {
        match self {
            Self::Tail(root, _) => core::slice::from_ref(root),
            Self::Arms { arms, .. } => arms,
        }
    }

    fn leave(&self) -> &Leave {
        match self {
            Self::Tail(_, leave) | Self::Arms { leave, .. } => leave,
        }
    }
}

/// Cut blocks longer than two pieces into a chain of blocks, never between a throwing operation
/// and the [CaughtOp] that must follow it.
fn chain_blocks(ctx: &mut Context, function: &FuncOp) {
    let blocks: Vec<Ptr<BasicBlock>> = function.get_region(ctx).deref(ctx).iter(ctx).collect();
    let mut rewriter = IRRewriter::<DummyListener>::default();
    for mut block in blocks {
        loop {
            let ops: Vec<Ptr<Operation>> = block.deref(ctx).iter(ctx).collect();
            if ops.len() <= 2 * PIECE {
                break;
            }
            let Some(at) = (PIECE..ops.len() - 1)
                .find(|&at| Operation::get_op::<CaughtOp>(ops[at], ctx).is_none())
            else {
                break;
            };
            let next = rewriter.split_block(
                ctx,
                block,
                OpInsertionPoint::AfterOperation(ops[at - 1]),
                None,
            );
            BrOp::new(ctx, next, vec![])
                .get_operation()
                .insert_at_back(block, ctx);
            block = next;
        }
    }
}

/// Split one function; whether it changed.
fn split(ctx: &mut Context, function: &FuncOp) -> Result<bool> {
    chain_blocks(ctx, function);
    let tree = Tree::of(ctx, function);
    let count = tree.blocks.len();
    let mut size: Vec<usize> = tree
        .blocks
        .iter()
        .map(|&block| block.deref(ctx).iter(ctx).count())
        .collect();
    let mut chosen = vec![false; count];
    // Children before parents: a block's remaining size counts its subtree after the parts
    // already chosen below it.
    let mut order = tree.subtree(0);
    order.reverse();
    let mut parts = Vec::new();
    for &block in &order {
        size[block] += tree.children[block].iter().map(|&c| size[c]).sum::<usize>();
        // A part above the limit would only move the oversized code.
        let mut candidates: Vec<(usize, Leave)> = tree.children[block]
            .iter()
            .filter(|&&c| (MINIMUM..=LIMIT).contains(&size[c]))
            .filter_map(|&c| Some((c, tree.outcome(c)?)))
            .collect();
        candidates.sort_by_key(|&(c, _)| std::cmp::Reverse(size[c]));
        for (child, leave) in candidates {
            if size[block] <= TARGET {
                break;
            }
            if arguments_of(ctx, &tree.pointers(&tree.subtree(child))).is_some() {
                size[block] -= size[child] - 2;
                chosen[child] = true;
                parts.push(Part::Tail(child, leave));
            }
        }
        if size[block] <= TARGET {
            continue;
        }
        // Many small arms of a branch table go in groups of arms that leave alike.
        let mut arms: Vec<(usize, Leave)> = table_targets(ctx, &tree, block)
            .into_iter()
            .filter(|&arm| !chosen[arm] && size[arm] <= TARGET && tree.idom[arm] == block)
            .filter_map(|arm| Some((arm, tree.outcome(arm)?)))
            .collect();
        arms.sort_by_key(|(_, leave)| match &leave.exit {
            Exit::To(target) => *target,
            Exit::Select(targets) => targets[0],
            Exit::Closed => usize::MAX,
        });
        let mut groups: Vec<(Vec<usize>, Leave, usize)> = Vec::new();
        for (arm, leave) in arms {
            match groups.last_mut() {
                Some((group, same, total)) if *same == leave && *total + size[arm] <= TARGET => {
                    group.push(arm);
                    *total += size[arm];
                }
                _ => groups.push((vec![arm], leave, size[arm])),
            }
        }
        for (group, leave, weight) in groups {
            if size[block] <= TARGET || weight < MINIMUM {
                continue;
            }
            let blocks: Vec<usize> = group.iter().flat_map(|&arm| tree.subtree(arm)).collect();
            if arguments_of(ctx, &tree.pointers(&blocks)).is_some() {
                size[block] -= weight - 2;
                for &arm in &group {
                    chosen[arm] = true;
                }
                parts.push(Part::Arms {
                    table: block,
                    arms: group,
                    leave,
                });
            }
        }
    }
    if parts.is_empty() {
        return Ok(false);
    }
    let returned = TypedHandle::<FunctionType>::from_handle(function.get_type(ctx), ctx)?
        .deref(ctx)
        .res_types();
    let name = function.get_symbol_name(ctx);
    let mut removed = vec![false; count];
    // Blocks a part's call adds after its stub, which move with any part enclosing the stub.
    let mut added: Vec<Vec<Ptr<BasicBlock>>> = vec![Vec::new(); count];
    // Deeper parts first: each leaves a stub inside any enclosing part.
    parts.sort_by_key(|part| std::cmp::Reverse(tree.preorder[part.first()]));
    for (number, part) in parts.into_iter().enumerate() {
        let blocks: Vec<usize> = part
            .roots()
            .iter()
            .flat_map(|&root| tree.subtree(root))
            .filter(|&b| !removed[b])
            .collect();
        let mut originals = tree.pointers(&blocks);
        originals.extend(blocks.iter().flat_map(|&b| added[b].iter().copied()));
        let Some(crossing) = arguments_of(ctx, &originals) else {
            continue;
        };
        let leave = part.leave();
        let (results, exit) = match &leave.exit {
            Exit::Closed => (returned.clone(), Continue::Return),
            &Exit::To(target) => {
                let target = tree.blocks[target];
                let types = target
                    .deref(ctx)
                    .arguments()
                    .map(|argument| argument.get_type(ctx))
                    .collect();
                (types, Continue::Exit(target))
            }
            Exit::Select(targets) => {
                let targets: Vec<Ptr<BasicBlock>> =
                    targets.iter().map(|&t| tree.blocks[t]).collect();
                let mut types = vec![FP64Type::get(ctx).into()];
                for &target in &targets {
                    types.extend(arguments_types(ctx, target));
                }
                (types, Continue::Select(targets))
            }
        };
        let target = Target {
            callee: Legaliser::default().legalise(&format!("{name}__part{number}")),
            results,
            exit,
            handler: leave.handler.map(|handler| tree.blocks[handler]),
        };
        match part {
            Part::Tail(root, _) => {
                let created = outline_tail(ctx, function, &originals, &crossing, &target)?;
                for &block in &blocks[1..] {
                    removed[block] = true;
                }
                added[root] = created;
            }
            Part::Arms { table, arms, .. } => {
                let arms: Vec<_> = arms.iter().map(|&arm| tree.blocks[arm]).collect();
                let stub = tree.blocks[table];
                let created =
                    outline_arms(ctx, function, stub, &arms, &originals, &crossing, &target)?;
                for &block in &blocks {
                    removed[block] = true;
                }
                added[table].extend(created);
            }
        }
    }
    Ok(true)
}

/// The function a part becomes: its name, its results, where control continues after it, and
/// the exception handler its throws branch to.
struct Target {
    callee: Identifier,
    results: Vec<TypeHandle>,
    exit: Continue,
    handler: Option<Ptr<BasicBlock>>,
}

/// Where control continues after a part's call: returning its results, at a block taking
/// them, or at the block among several whose index it returns first, taking its slots.
enum Continue {
    Return,
    Exit(Ptr<BasicBlock>),
    Select(Vec<Ptr<BasicBlock>>),
}

/// The blocks the branch table ending `block` selects, in table order.
fn table_targets(ctx: &Context, tree: &Tree, block: usize) -> Vec<usize> {
    let block = tree.blocks[block];
    let Some(terminator) = block.deref(ctx).get_terminator(ctx) else {
        return Vec::new();
    };
    if Operation::get_op::<BrTableOp>(terminator, ctx).is_none() {
        return Vec::new();
    }
    let mut seen = HashSet::new();
    terminator
        .deref(ctx)
        .successors()
        .filter_map(|target| tree.index.get(&target).copied())
        .filter(|&target| seen.insert(target))
        .collect()
}

/// The values the blocks use from outside them, in first use order, when the blocks neither
/// await nor call asynchronously and take at most [ARGUMENTS] values other than constants
/// and memory locals.
fn arguments_of(ctx: &Context, blocks: &[Ptr<BasicBlock>]) -> Option<Vec<Value>> {
    let mut defined = HashSet::new();
    for &block in blocks {
        let block = block.deref(ctx);
        defined.extend(block.arguments());
        for op in block.iter(ctx) {
            defined.extend(op.deref(ctx).results());
        }
    }
    let mut crossing = Vec::new();
    let mut seen = HashSet::new();
    for &block in blocks {
        for op in block.deref(ctx).iter(ctx) {
            if matches!(
                OperationKind::classify(ctx, op),
                OperationKind::Await | OperationKind::Call { asynchronous: true }
            ) {
                return None;
            }
            for value in op.deref(ctx).operands() {
                if defined.contains(&value) || !seen.insert(value) {
                    continue;
                }
                let definition = value.defining_op();
                if definition.is_some_and(|op| Operation::get_op::<LocalOp>(op, ctx).is_some()) {
                    return None;
                }
                crossing.push(value);
            }
        }
    }
    let passed = crossing
        .iter()
        .filter(|value| !is_constant(ctx, value))
        .count();
    (passed <= ARGUMENTS).then_some(crossing)
}

fn is_constant(ctx: &Context, value: &Value) -> bool {
    value
        .defining_op()
        .is_some_and(|op| Operation::get_op::<ConstantOp>(op, ctx).is_some())
}

/// A new function after `function` taking `leading` and the non-constant `crossing` values,
/// with the constants among them recreated and `blocks` cloned into it, their edges to the exit
/// returning its arguments; returns it, the values it takes and the clone mapping.
fn new_part(
    ctx: &mut Context,
    function: &FuncOp,
    leading: Vec<Value>,
    blocks: &[Ptr<BasicBlock>],
    crossing: &[Value],
    target: &Target,
) -> (FuncOp, Vec<Value>, IrMapping) {
    let mut parameters = leading;
    for &value in crossing {
        if !is_constant(ctx, &value) && !parameters.contains(&value) {
            parameters.push(value);
        }
    }
    let types = parameters.iter().map(|value| value.get_type(ctx)).collect();
    let ty = FunctionType::get(ctx, types, target.results.clone());
    let part = FuncOp::new(ctx, target.callee.clone(), ty);
    part.get_operation()
        .insert_after(ctx, function.get_operation());
    let entry = part.get_entry_block(ctx);
    let mut mapper = IrMapping::new();
    let mut rewriter = IRRewriter::<DummyListener>::default();
    for (index, &value) in parameters.iter().enumerate() {
        let argument = entry.deref(ctx).get_argument(index);
        mapper.map_value(value, argument);
    }
    let constants: Vec<Ptr<Operation>> = crossing
        .iter()
        .filter(|v| is_constant(ctx, v))
        .filter_map(Value::defining_op)
        .collect();
    for op in constants {
        let copy = clone_operation(op, ctx, &mut rewriter, &mut mapper);
        copy.insert_at_back(entry, ctx);
    }
    clone_blocks_into(
        blocks,
        part.get_region(ctx),
        ctx,
        &mut rewriter,
        &mut mapper,
    );
    // Edges leaving the part return what its caller continues with, or rethrow.
    let mut exits: Vec<(Ptr<BasicBlock>, Ptr<BasicBlock>)> = match &target.exit {
        Continue::Return => Vec::new(),
        &Continue::Exit(exit) => {
            let returning = BasicBlock::new(ctx, None, target.results.clone());
            returning.insert_at_back(part.get_region(ctx), ctx);
            let values = returning.deref(ctx).arguments().collect();
            ReturnOp::new(ctx, values)
                .get_operation()
                .insert_at_back(returning, ctx);
            vec![(exit, returning)]
        }
        Continue::Select(targets) => {
            let mut exits = Vec::new();
            for (index, &exit) in targets.iter().enumerate() {
                let returning = BasicBlock::new(ctx, None, arguments_types(ctx, exit));
                returning.insert_at_back(part.get_region(ctx), ctx);
                let selected = ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(index as f64)));
                selected.get_operation().insert_at_back(returning, ctx);
                let mut values = vec![selected.get_result(ctx)];
                for (other, &slot) in targets.iter().enumerate() {
                    if other == index {
                        values.extend(returning.deref(ctx).arguments());
                        continue;
                    }
                    for ty in arguments_types(ctx, slot) {
                        let filler = zero(ctx, ty);
                        filler.get_operation().insert_at_back(returning, ctx);
                        values.push(filler.get_result(ctx));
                    }
                }
                ReturnOp::new(ctx, values)
                    .get_operation()
                    .insert_at_back(returning, ctx);
                exits.push((exit, returning));
            }
            exits
        }
    };
    if let Some(handler) = target.handler {
        let types = handler
            .deref(ctx)
            .arguments()
            .map(|argument| argument.get_type(ctx))
            .collect();
        let rethrowing = BasicBlock::new(ctx, None, types);
        rethrowing.insert_at_back(part.get_region(ctx), ctx);
        let status = rethrowing.deref(ctx).get_argument(0);
        RethrowOp::new(ctx, status)
            .get_operation()
            .insert_at_back(rethrowing, ctx);
        exits.push((handler, rethrowing));
    }
    if !exits.is_empty() {
        let copies: Vec<Ptr<BasicBlock>> = blocks
            .iter()
            .filter_map(|&block| mapper.lookup_block(block))
            .collect();
        for copy in copies {
            let Some(terminator) = copy.deref(ctx).get_terminator(ctx) else {
                continue;
            };
            let successors: Vec<Ptr<BasicBlock>> = terminator.deref(ctx).successors().collect();
            for (position, successor) in successors.into_iter().enumerate() {
                if let Some(&(_, returning)) = exits.iter().find(|(exit, _)| *exit == successor) {
                    Operation::replace_successor(terminator, ctx, position, returning);
                }
            }
        }
    }
    (part, parameters, mapper)
}

/// Append the call of the part to `block`, branching to its handler when it throws, then return
/// its results or continue where it says.
fn call_part(
    ctx: &mut Context,
    function: &FuncOp,
    mut block: Ptr<BasicBlock>,
    parameters: Vec<Value>,
    target: &Target,
) -> Vec<Ptr<BasicBlock>> {
    let mut created = Vec::new();
    let call = CallOp::new(
        ctx,
        target.callee.clone(),
        parameters,
        target.results.clone(),
    );
    call.get_operation().insert_at_back(block, ctx);
    let values: Vec<Value> = call.get_operation().deref(ctx).results().collect();
    if let Some(handler) = target.handler {
        let caught = CaughtOp::new(ctx);
        caught.get_operation().insert_at_back(block, ctx);
        let status = caught.get_result(ctx);
        let zero = crate::integer_constant(ctx, 32, 0);
        zero.get_operation().insert_at_back(block, ctx);
        let failed = CompareOp::new(ctx, CompareKind::Ne, status, zero.get_result(ctx));
        failed.get_operation().insert_at_back(block, ctx);
        let next = BasicBlock::new(ctx, None, vec![]);
        next.insert_at_back(function.get_region(ctx), ctx);
        let failed = failed.get_result(ctx);
        CondBrOp::new(ctx, failed, handler, vec![status], next, vec![])
            .get_operation()
            .insert_at_back(block, ctx);
        created.push(next);
        block = next;
    }
    let next = match &target.exit {
        Continue::Return => ReturnOp::new(ctx, values).get_operation(),
        &Continue::Exit(exit) => BrOp::new(ctx, exit, values).get_operation(),
        Continue::Select(targets) => {
            // Each exit takes its own slots after the index.
            let mut offset = 1;
            let mut bridges = Vec::new();
            for &exit in targets {
                let count = exit.deref(ctx).arguments().count();
                let bridge = BasicBlock::new(ctx, None, vec![]);
                bridge.insert_at_back(function.get_region(ctx), ctx);
                BrOp::new(ctx, exit, values[offset..offset + count].to_vec())
                    .get_operation()
                    .insert_at_back(bridge, ctx);
                offset += count;
                bridges.push(bridge);
            }
            created.extend(bridges.iter().copied());
            BrTableOp::new(ctx, values[0], bridges.clone(), bridges[0]).get_operation()
        }
    };
    next.insert_at_back(block, ctx);
    created
}

fn erase_blocks(ctx: &mut Context, blocks: &[Ptr<BasicBlock>]) {
    for &block in blocks {
        BasicBlock::drop_all_uses(block, ctx);
    }
    for &block in blocks {
        BasicBlock::erase(block, ctx);
    }
}

fn lost<T>(what: &'static str) -> Result<T> {
    pliron::input_err_noloc!(perry_wit_diagnostics::Diagnostic::internal(what))
}

/// Move a subtree (its root first) into the part; the root stays as the stub its predecessors
/// branch to, passing its block arguments on.
fn outline_tail(
    ctx: &mut Context,
    function: &FuncOp,
    blocks: &[Ptr<BasicBlock>],
    crossing: &[Value],
    target: &Target,
) -> Result<Vec<Ptr<BasicBlock>>> {
    let root = blocks[0];
    let leading: Vec<Value> = root.deref(ctx).arguments().collect();
    let roots = leading.len();
    let (part, parameters, mapper) = new_part(ctx, function, leading, blocks, crossing, target);
    let Some(copied) = mapper.lookup_block(root) else {
        return lost("an outlined part lost its root");
    };
    let entry = part.get_entry_block(ctx);
    let forwarded = (0..roots)
        .map(|index| entry.deref(ctx).get_argument(index))
        .collect();
    BrOp::new(ctx, copied, forwarded)
        .get_operation()
        .insert_at_back(entry, ctx);
    let terminator = root.deref(ctx).get_terminator(ctx);
    if let Some(terminator) = terminator {
        Operation::erase(terminator, ctx);
    }
    erase_blocks(ctx, &blocks[1..]);
    let remaining: Vec<_> = root.deref(ctx).iter(ctx).collect();
    for op in remaining.into_iter().rev() {
        Operation::erase(op, ctx);
    }
    Ok(call_part(ctx, function, root, parameters, target))
}

/// Move the `arms` a branch table selects, with the `blocks` they dominate, into the part,
/// which selects among them with its own table; the table's edges to them go to a stub.
fn outline_arms(
    ctx: &mut Context,
    function: &FuncOp,
    table: Ptr<BasicBlock>,
    arms: &[Ptr<BasicBlock>],
    blocks: &[Ptr<BasicBlock>],
    crossing: &[Value],
    target: &Target,
) -> Result<Vec<Ptr<BasicBlock>>> {
    let Some(terminator) = table.deref(ctx).get_terminator(ctx) else {
        return lost("an outlined branch table lost its terminator");
    };
    let index = terminator.deref(ctx).get_operand(0);
    let (part, parameters, mapper) = new_part(ctx, function, vec![index], blocks, crossing, target);
    let copies: Option<Vec<Ptr<BasicBlock>>> =
        arms.iter().map(|&arm| mapper.lookup_block(arm)).collect();
    let Some(copies) = copies else {
        return lost("an outlined branch table lost an arm");
    };
    // Indices of other arms never reach the part: they take its first arm.
    let mut successors: Vec<Ptr<BasicBlock>> = terminator
        .deref(ctx)
        .successors()
        .map(|successor| {
            arms.iter()
                .position(|&arm| arm == successor)
                .map_or(copies[0], |at| copies[at])
        })
        .collect();
    let Some(default) = successors.pop() else {
        return lost("a branch table without a default");
    };
    let entry = part.get_entry_block(ctx);
    let selected = entry.deref(ctx).get_argument(0);
    BrTableOp::new(ctx, selected, successors, default)
        .get_operation()
        .insert_at_back(entry, ctx);
    let stub = BasicBlock::new(ctx, None, vec![]);
    stub.insert_at_back(function.get_region(ctx), ctx);
    let targets: Vec<Ptr<BasicBlock>> = terminator.deref(ctx).successors().collect();
    for (position, successor) in targets.into_iter().enumerate() {
        if arms.contains(&successor) {
            Operation::replace_successor(terminator, ctx, position, stub);
        }
    }
    erase_blocks(ctx, blocks);
    let mut created = vec![stub];
    created.extend(call_part(ctx, function, stub, parameters, target));
    Ok(created)
}
