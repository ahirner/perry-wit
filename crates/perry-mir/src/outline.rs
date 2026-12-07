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
    aggregates::{block_operations, functions},
    calls::{CallOp, is_atomic_construction},
    control::{BrOp, BrTableOp, ReturnOp},
    exceptions::{CaughtOp, RaiseOp, RethrowOp, branch_on_throw},
    locals::LocalOp,
    semantics::OperationKind,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::FPDoubleAttr,
        op_interfaces::{OneRegionInterface, OneResultInterface, SymbolOpInterface},
        ops::{ConstantOp, FuncOp},
        type_interfaces::FunctionTypeInterface,
        types::{FP64Type, FunctionType, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    graph::{
        dominance::compute_dominator_tree,
        walkers::{Direction, interruptible::walk_advance},
    },
    identifier::Identifier,
    irbuild::{
        IRStatus,
        cloning::{IrMapping, clone_blocks_into, clone_operation},
        inserter::OpInsertionPoint,
        listener::DummyListener,
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::ContainsLinkedList,
    op::Op,
    operation::Operation,
    pass::PassResult,
    result::Result,
    symbol_table::SymbolTableCollection,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use std::{
    cmp::Reverse,
    collections::{HashMap, HashSet},
    ops::{Index, IndexMut},
};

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
    let mut symbols = SymbolTableCollection::new();
    for function in functions(root, ctx) {
        if is_atomic_construction(ctx, &function)
            || block_operations(ctx, &function).nth(LIMIT).is_none()
        {
            continue;
        }
        if split(ctx, &function, &mut symbols)? {
            result.ir_changed = IRStatus::Changed;
        }
    }
    Ok(result)
}

/// A block's position in its [Tree], minted only by [Tree::of].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Id(usize);

/// A function's reachable blocks in dominator-tree preorder, so the subtree of a block, it and
/// the blocks it dominates, is the `span` of blocks from it.
struct Tree {
    nodes: Vec<Node>,
    ids_by_block: HashMap<Ptr<BasicBlock>, Id>,
    exits: ExitPool,
}

#[derive(Default)]
struct ExitPool(Vec<Id>);

struct ExitSpan(std::ops::Range<usize>);

impl ExitPool {
    fn append(&mut self, exits: &[Id]) -> ExitSpan {
        let start = self.0.len();
        self.0.extend_from_slice(exits);
        ExitSpan(start..self.0.len())
    }
}

impl Index<&ExitSpan> for ExitPool {
    type Output = [Id];

    fn index(&self, span: &ExitSpan) -> &[Id] {
        &self.0[span.0.clone()]
    }
}

struct Node {
    block: Ptr<BasicBlock>,
    /// The immediate dominator, none for the entry.
    parent: Option<Id>,
    span: usize,
    /// The blocks control leaves the subtree for, sorted, or none if more than [EXITS].
    exits: Option<ExitSpan>,
    /// Whether the subtree returns from inside it.
    returns: bool,
    /// Whether the block takes only scalar arguments, so a part can continue at it by index.
    scalar: bool,
    /// Whether the block is an exception handler, see [catches].
    handler: bool,
    /// Operations of the subtree that stay inline: the block's own at first, then those left
    /// after the parts chosen below it.
    size: usize,
    /// Whether the block roots a chosen part.
    chosen: bool,
    /// Whether the block moved into a part.
    removed: bool,
    /// Stub blocks created while outlining that this block owns.
    stubs: Vec<Ptr<BasicBlock>>,
}

/// Where control leaves a subtree other than by returning or throwing: nowhere, one block, or
/// several blocks with scalar arguments.
#[derive(PartialEq, Eq)]
enum Exit {
    Closed,
    To(Id),
    Select(Vec<Id>),
}

/// How control leaves a subtree: its exit, and the exception handler it branches to, if any.
#[derive(PartialEq, Eq)]
struct Leave {
    exit: Exit,
    handler: Option<Id>,
}

/// The distinct blocks outside a subtree that control reaches from inside it; more than this
/// many count as too many to outline the subtree, or any enclosing one.
const EXITS: usize = 8;

impl Index<Id> for Tree {
    type Output = Node;
    fn index(&self, id: Id) -> &Node {
        &self.nodes[id.0]
    }
}

impl IndexMut<Id> for Tree {
    fn index_mut(&mut self, id: Id) -> &mut Node {
        &mut self.nodes[id.0]
    }
}

impl Tree {
    fn of(ctx: &Context, function: &FuncOp) -> Self {
        let region = function.get_region(ctx);
        // Preorder, each node below the innermost one still open.
        let mut walk = (Vec::new(), Vec::new());
        let _ = compute_dominator_tree(ctx, &region).walk(
            &mut walk,
            Direction::Forward,
            |(nodes, open): &mut (Vec<Node>, Vec<usize>), block| {
                let parent = open.last().copied().map(Id);
                open.push(nodes.len());
                nodes.push(Node::new(ctx, block, parent));
                walk_advance::<()>()
            },
            |(_, open), _| {
                open.pop();
                walk_advance()
            },
        );
        let nodes = walk.0;
        let ids_by_block = nodes
            .iter()
            .enumerate()
            .map(|(i, node)| (node.block, Id(i)))
            .collect();
        let mut tree = Self {
            nodes,
            ids_by_block,
            exits: ExitPool::default(),
        };
        for id in tree.ids().rev() {
            if let (Some(parent), span) = (tree[id].parent, tree[id].span) {
                tree[parent].span += span;
            }
        }
        let mut exits = Vec::new();
        // Children before parents.
        for id in tree.ids().rev() {
            let terminator = tree[id].block.deref(ctx).get_terminator(ctx);
            exits.clear();
            if let Some(terminator) = terminator {
                exits.extend(terminator.deref(ctx).successors().map(|s| tree.id(s)));
            }
            let mut returns = terminator.is_some_and(|t| Operation::is_op::<ReturnOp>(t, ctx));
            let bounded = tree.children(id).all(|child| {
                let Some(span) = &tree[child].exits else {
                    return false;
                };
                returns |= tree[child].returns;
                exits.extend_from_slice(&tree.exits[span]);
                true
            });
            tree[id].returns = returns;
            if bounded {
                exits.retain(|&target| !tree.contains(id, target));
                exits.sort_unstable();
                exits.dedup();
                if exits.len() <= EXITS {
                    tree[id].exits = Some(tree.exits.append(&exits));
                }
            }
        }
        tree
    }

    fn ids(&self) -> impl DoubleEndedIterator<Item = Id> + ExactSizeIterator + use<> {
        (0..self.nodes.len()).map(Id)
    }

    /// The position of `block`, a successor of a reachable block.
    fn id(&self, block: Ptr<BasicBlock>) -> Id {
        let Some(&id) = self.ids_by_block.get(&block) else {
            panic!("a reachable block's successor lies outside the dominator tree");
        };
        id
    }

    /// Whether `block` lies in the subtree of `root`.
    fn contains(&self, root: Id, block: Id) -> bool {
        (root.0..root.0 + self[root].span).contains(&block.0)
    }

    /// `root` and the blocks it dominates.
    fn subtree(&self, root: Id) -> impl Iterator<Item = Id> + use<> {
        (root.0..root.0 + self[root].span).map(Id)
    }

    /// The blocks `id` immediately dominates: each subtree follows the one before it.
    fn children(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        let end = id.0 + self[id].span;
        let first = Some(id.0 + 1).filter(|&first| first < end);
        std::iter::successors(first, move |&child| {
            Some(child + self[Id(child)].span).filter(|&next| next < end)
        })
        .map(Id)
    }

    fn blocks(&self, ids: impl IntoIterator<Item = Id>) -> Vec<Ptr<BasicBlock>> {
        ids.into_iter().map(|id| self[id].block).collect()
    }

    /// How control leaves the subtree of `root`, if it can be outlined: only by returning, to
    /// one block, or to a few blocks with scalar arguments, besides rethrowing to a handler.
    fn outcome(&self, root: Id) -> Option<Leave> {
        let exits = &self.exits[self[root].exits.as_ref()?];
        let mut handlers = exits.iter().copied().filter(|&id| self[id].handler);
        let handler = handlers.next();
        if handlers.next().is_some() {
            return None;
        }
        let mut targets = exits.iter().copied().filter(|&id| Some(id) != handler);
        let exit = match (targets.next(), targets.next()) {
            (None, _) => Exit::Closed,
            _ if self[root].returns => return None,
            (Some(id), None) => Exit::To(id),
            (Some(first), Some(second)) => {
                let targets: Vec<_> = [first, second].into_iter().chain(targets).collect();
                if !targets.iter().all(|&id| self[id].scalar) {
                    return None;
                }
                Exit::Select(targets)
            }
        };
        Some(Leave { exit, handler })
    }

    /// Choose `part` when its blocks can take the values crossing into them as arguments: its
    /// call leaves two operations of its `weight` inline at `block`.
    fn choose(
        &mut self,
        ctx: &Context,
        block: Id,
        part: Part,
        weight: usize,
        parts: &mut Vec<Part>,
    ) {
        let blocks = self.blocks(part.roots().flat_map(|root| self.subtree(root)));
        if arguments_of(ctx, &blocks).is_some() {
            self[block].size -= weight - 2;
            for root in part.roots() {
                self[root].chosen = true;
            }
            parts.push(part);
        }
    }
}

impl Node {
    fn new(ctx: &Context, block: Ptr<BasicBlock>, parent: Option<Id>) -> Self {
        Self {
            block,
            parent,
            span: 1,
            exits: None,
            returns: false,
            scalar: block
                .deref(ctx)
                .arguments()
                .all(|argument| is_scalar(ctx, argument.get_type(ctx))),
            handler: catches(ctx, block),
            size: block.deref(ctx).iter(ctx).count(),
            chosen: false,
            removed: false,
            stubs: Vec::new(),
        }
    }
}

/// Whether `block` takes one argument, which every edge to it passes from a [CaughtOp] or a
/// [RaiseOp]: an exception status with its exception pending.
fn catches(ctx: &Context, block: Ptr<BasicBlock>) -> bool {
    let block_ref = block.deref(ctx);
    let mut arguments = block_ref.arguments();
    let (Some(status), None) = (arguments.next(), arguments.next()) else {
        return false;
    };
    let uses = block.uses(ctx);
    !uses.is_empty()
        && uses.into_iter().all(|edge| {
            let source = edge.user_op();
            let mut forwarded = pliron_control::forwarded_arguments(ctx, source)
                .filter(|&(_, argument)| argument == status)
                .peekable();
            forwarded.peek().is_some()
                && forwarded.all(|(position, _)| {
                    source
                        .deref(ctx)
                        .get_operand(position)
                        .defining_op()
                        .is_some_and(|op| crate::is_any::<(CaughtOp, RaiseOp)>(ctx, op))
                })
        })
}

/// Whether a value of type `ty` has a zero to fill a slot with: `f64` or a signless integer.
fn is_scalar(ctx: &Context, ty: TypeHandle) -> bool {
    ty.deref(ctx).is::<FP64Type>()
        || ty
            .deref(ctx)
            .downcast_ref::<IntegerType>()
            .is_some_and(|integer| integer.signedness() == Signedness::Signless)
}

/// The zero of a scalar type.
fn zero(ctx: &mut Context, ty: TypeHandle) -> ConstantOp {
    let width = ty
        .deref(ctx)
        .downcast_ref::<IntegerType>()
        .map(IntegerType::width);
    match width {
        Some(width) => crate::integer_constant(ctx, width, 0),
        None => ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(0.0))),
    }
}

fn arguments_types(ctx: &Context, block: Ptr<BasicBlock>) -> Vec<TypeHandle> {
    block
        .deref(ctx)
        .arguments()
        .map(|argument| argument.get_type(ctx))
        .collect()
}

/// Point the edges of `terminator` that `to` maps there elsewhere.
fn redirect(
    ctx: &mut Context,
    terminator: Ptr<Operation>,
    to: impl Fn(Ptr<BasicBlock>) -> Option<Ptr<BasicBlock>>,
) {
    let count = terminator.deref(ctx).get_num_successors();
    for position in 0..count {
        let successor = terminator.deref(ctx).get_successor(position);
        if let Some(block) = to(successor) {
            Operation::replace_successor(terminator, ctx, position, block);
        }
    }
}

/// A region to outline, with where control leaves it: the subtree of one root, entered at the
/// root, or the subtrees of roots a branch table selects, which the new function selects among
/// with its own table.
struct Part {
    root: Id,
    table: Option<TableArms>,
    leave: Leave,
}

struct TableArms {
    block: Id,
    branch: BrTableOp,
    others: Vec<Id>,
}

impl Part {
    fn roots(&self) -> impl Iterator<Item = Id> + '_ {
        std::iter::once(self.root).chain(self.table.iter().flat_map(|t| t.others.iter().copied()))
    }
}

/// Cut blocks longer than two pieces into a chain of blocks, never between a throwing operation
/// and the [CaughtOp] that must follow it; whether any block was cut.
fn chain_blocks(ctx: &mut Context, function: &FuncOp) -> bool {
    let blocks: Vec<Ptr<BasicBlock>> = function.get_region(ctx).deref(ctx).iter(ctx).collect();
    let mut rewriter = IRRewriter::<DummyListener>::default();
    let mut cut = false;
    for block in blocks {
        let count = block.deref(ctx).iter(ctx).count();
        let mut cuts = Vec::new();
        let mut start = 0;
        for (index, op) in block.iter(ctx).enumerate() {
            if count - start <= 2 * PIECE {
                break;
            }
            if index - start >= PIECE && index + 1 < count && !Operation::is_op::<CaughtOp>(op, ctx)
            {
                cuts.push(op);
                start = index;
            }
        }
        // split_block moves the suffix. Cutting from the tail moves each original op once.
        for first in cuts.into_iter().rev() {
            let next =
                rewriter.split_block(ctx, block, OpInsertionPoint::BeforeOperation(first), None);
            BrOp::new(ctx, next, vec![])
                .get_operation()
                .insert_at_back(block, ctx);
            cut = true;
        }
    }
    cut
}

/// Split one function; whether it changed.
fn split(
    ctx: &mut Context,
    function: &FuncOp,
    symbols: &mut SymbolTableCollection,
) -> Result<bool> {
    let chained = chain_blocks(ctx, function);
    let mut tree = Tree::of(ctx, function);
    let mut parts = Vec::new();
    // Children before parents: a block's remaining size counts its subtree after the parts
    // already chosen below it.
    for block in tree.ids().rev() {
        let below: usize = tree.children(block).map(|child| tree[child].size).sum();
        tree[block].size += below;
        if tree[block].size <= TARGET {
            continue;
        }
        // A part above the limit would only move the oversized code.
        let mut candidates: Vec<(Id, Leave)> = tree
            .children(block)
            .filter(|&child| (MINIMUM..=LIMIT).contains(&tree[child].size))
            .filter_map(|child| Some((child, tree.outcome(child)?)))
            .collect();
        candidates.sort_by_key(|&(child, _)| Reverse(tree[child].size));
        for (child, leave) in candidates {
            if tree[block].size <= TARGET {
                break;
            }
            let part = Part {
                table: None,
                root: child,
                leave,
            };
            let weight = tree[child].size;
            tree.choose(ctx, block, part, weight, &mut parts);
        }
        if tree[block].size <= TARGET {
            continue;
        }
        // Many small arms of a branch table go in groups of arms that leave alike.
        let Some(table) = tree[block]
            .block
            .deref(ctx)
            .get_terminator(ctx)
            .and_then(|op| Operation::get_op::<BrTableOp>(op, ctx))
        else {
            continue;
        };
        let mut arms: Vec<(usize, Id, Leave)> = table
            .get_operation()
            .deref(ctx)
            .successors()
            .map(|s| tree.id(s))
            .enumerate()
            .filter(|&(_, arm)| {
                let node = &tree[arm];
                !node.chosen && node.size <= TARGET && node.parent == Some(block)
            })
            .filter_map(|(position, arm)| Some((position, arm, tree.outcome(arm)?)))
            .collect();
        // Each arm once, at its first position, then arms that leave alike next to each other.
        arms.sort_by_key(|&(position, arm, _)| (arm, position));
        arms.dedup_by_key(|&mut (_, arm, _)| arm);
        arms.sort_by_key(|(position, _, leave)| {
            let first = match &leave.exit {
                Exit::To(target) => Some(*target),
                Exit::Select(targets) => targets.first().copied(),
                Exit::Closed => None,
            };
            (first.is_none(), first, *position)
        });
        let mut arms = arms
            .into_iter()
            .map(|(_, arm, leave)| (arm, leave))
            .peekable();
        while let Some((root, leave)) = arms.next() {
            if tree[block].size <= TARGET {
                break;
            }
            let mut weight = tree[root].size;
            let mut others = Vec::new();
            while let Some((arm, _)) = arms
                .next_if(|(arm, outcome)| *outcome == leave && weight + tree[*arm].size <= TARGET)
            {
                others.push(arm);
                weight += tree[arm].size;
            }
            if weight >= MINIMUM {
                let part = Part {
                    root,
                    leave,
                    table: Some(TableArms {
                        block,
                        branch: table,
                        others,
                    }),
                };
                tree.choose(ctx, block, part, weight, &mut parts);
            }
        }
    }
    if parts.is_empty() {
        return Ok(chained);
    }
    let returned = TypedHandle::<FunctionType>::from_handle(function.get_type(ctx), ctx)?
        .deref(ctx)
        .res_types();
    let name = function.get_symbol_name(ctx);
    // Deeper parts first: each leaves a stub inside any enclosing part.
    parts.sort_by_key(|part| Reverse(part.root));
    let mut number = 0;
    for part in parts {
        let blocks: Vec<Id> = part
            .roots()
            .flat_map(|root| tree.subtree(root))
            .filter(|&block| !tree[block].removed)
            .collect();
        let mut originals = tree.blocks(blocks.iter().copied());
        originals.extend(
            blocks
                .iter()
                .flat_map(|&block| tree[block].stubs.iter().copied()),
        );
        let Some(crossing) = arguments_of(ctx, &originals) else {
            continue;
        };
        let results = match &part.leave.exit {
            Exit::Closed => returned.clone(),
            &Exit::To(target) => arguments_types(ctx, tree[target].block),
            Exit::Select(targets) => {
                let mut types = vec![FP64Type::get(ctx).into()];
                for &target in targets {
                    types.extend(arguments_types(ctx, tree[target].block));
                }
                types
            }
        };
        let callee = loop {
            let candidate = Identifier::try_new(format!("{name}__part{number}"))?;
            number += 1;
            if symbols
                .lookup_symbol_in_nearest_table(ctx, function.get_operation(), &candidate)
                .is_none()
            {
                break candidate;
            }
        };
        let target = Target {
            callee,
            results,
            leave: &part.leave,
        };
        let created = outline(ctx, function, &tree, &part, &originals, &crossing, &target)?;
        for &block in &blocks {
            tree[block].stubs.clear();
            tree[block].removed = true;
        }
        match part.table {
            Some(table) => tree[table.block].stubs.extend(created),
            // A subtree's root stays as the stub its call follows.
            None => {
                tree[part.root].removed = false;
                tree[part.root].stubs = created;
            }
        }
    }
    Ok(true)
}

/// The function a part becomes: its name, its results, and how control leaves it.
struct Target<'a> {
    callee: Identifier,
    results: Vec<TypeHandle>,
    leave: &'a Leave,
}

/// The values the blocks use from outside them, in first use order, when the blocks neither
/// await nor call asynchronously and take at most [ARGUMENTS] values other than constants
/// and memory locals.
fn arguments_of(ctx: &Context, blocks: &[Ptr<BasicBlock>]) -> Option<Vec<Value>> {
    let inside: HashSet<_> = blocks.iter().copied().collect();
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
                let owner = match value.defining_entity() {
                    pliron::value::DefiningEntity::Block(block) => Some(block),
                    pliron::value::DefiningEntity::Op(op) => op.deref(ctx).get_parent_block(),
                };
                if owner.is_some_and(|block| inside.contains(&block)) || !seen.insert(value) {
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
        .filter(|value| !crate::is_constant(ctx, value))
        .count();
    (passed <= ARGUMENTS).then_some(crossing)
}

/// A new function after `function` taking `leading` and the non-constant `crossing` values,
/// with the constants among them recreated and `blocks` cloned into it, their edges leaving the
/// part returning what its caller continues with, or rethrowing; returns it, the values it takes
/// and the clone mapping.
fn new_part(
    ctx: &mut Context,
    function: &FuncOp,
    tree: &Tree,
    leading: Vec<Value>,
    blocks: &[Ptr<BasicBlock>],
    crossing: &[Value],
    target: &Target,
) -> (FuncOp, Vec<Value>, IrMapping) {
    let mut parameters = leading;
    for &value in crossing {
        if !crate::is_constant(ctx, &value) && !parameters.contains(&value) {
            parameters.push(value);
        }
    }
    let types = parameters.iter().map(|value| value.get_type(ctx)).collect();
    let ty = FunctionType::get(ctx, types, target.results.clone());
    let part = FuncOp::new(ctx, target.callee.clone(), ty);
    let origin = crate::calls::exec_origin(ctx, function);
    if origin != crate::attrs::ExecOrigin::User {
        crate::calls::set_exec_origin(ctx, &part, origin);
    }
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
        .filter(|v| crate::is_constant(ctx, v))
        .filter_map(Value::defining_op)
        .collect();
    for op in constants {
        let copy = clone_operation(op, ctx, &mut rewriter, &mut mapper);
        copy.insert_at_back(entry, ctx);
    }
    let region = part.get_region(ctx);
    clone_blocks_into(blocks, region, ctx, &mut rewriter, &mut mapper);
    // A block of the part taking `types`, which its edges to `exit` go to instead.
    let mut exits: Vec<(Ptr<BasicBlock>, Ptr<BasicBlock>)> = Vec::new();
    let mut exit_block = |ctx: &mut Context, exit: Ptr<BasicBlock>, types| {
        let block = BasicBlock::new(ctx, None, types);
        block.insert_at_back(region, ctx);
        exits.push((exit, block));
        block
    };
    match &target.leave.exit {
        Exit::Closed => {}
        &Exit::To(exit) => {
            let returning = exit_block(ctx, tree[exit].block, target.results.clone());
            let values = returning.deref(ctx).arguments().collect();
            ReturnOp::new(ctx, values)
                .get_operation()
                .insert_at_back(returning, ctx);
        }
        Exit::Select(targets) => {
            for (index, &exit) in targets.iter().enumerate() {
                let exit = tree[exit].block;
                let returning = exit_block(ctx, exit, arguments_types(ctx, exit));
                let selected = ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(index as f64)));
                selected.get_operation().insert_at_back(returning, ctx);
                let mut values = vec![selected.get_result(ctx)];
                for (position, &other) in targets.iter().enumerate() {
                    if position == index {
                        values.extend(returning.deref(ctx).arguments());
                        continue;
                    }
                    for ty in arguments_types(ctx, tree[other].block) {
                        let filler = zero(ctx, ty);
                        filler.get_operation().insert_at_back(returning, ctx);
                        values.push(filler.get_result(ctx));
                    }
                }
                ReturnOp::new(ctx, values)
                    .get_operation()
                    .insert_at_back(returning, ctx);
            }
        }
    }
    if let Some(handler) = target.leave.handler {
        let handler = tree[handler].block;
        let rethrowing = exit_block(ctx, handler, arguments_types(ctx, handler));
        let status = rethrowing.deref(ctx).get_argument(0);
        RethrowOp::new(ctx, status)
            .get_operation()
            .insert_at_back(rethrowing, ctx);
    }
    for copy in blocks
        .iter()
        .filter_map(|&block| mapper.lookup_block(block))
    {
        let terminator = copy.deref(ctx).get_terminator(ctx);
        if let Some(terminator) = terminator {
            redirect(ctx, terminator, |successor| {
                exits
                    .iter()
                    .find(|(exit, _)| *exit == successor)
                    .map(|&(_, block)| block)
            });
        }
    }
    (part, parameters, mapper)
}

/// Append the call of the part to `block`, branching to its handler when it throws, then return
/// its results or continue where it says.
fn call_part(
    ctx: &mut Context,
    function: &FuncOp,
    tree: &Tree,
    mut block: Ptr<BasicBlock>,
    parameters: Vec<Value>,
    target: &Target,
) -> Result<Vec<Ptr<BasicBlock>>> {
    let mut created = Vec::new();
    let call = CallOp::new(
        ctx,
        target.callee.clone(),
        parameters,
        target.results.clone(),
    );
    call.get_operation().insert_at_back(block, ctx);
    let values: Vec<Value> = call.get_operation().deref(ctx).results().collect();
    let mut new_block = |ctx: &mut Context| {
        let next = BasicBlock::new(ctx, None, vec![]);
        next.insert_at_back(function.get_region(ctx), ctx);
        created.push(next);
        next
    };
    if let Some(handler) = target.leave.handler {
        let next = new_block(ctx);
        branch_on_throw(ctx, block, tree[handler].block, next);
        block = next;
    }
    let next = match &target.leave.exit {
        Exit::Closed => ReturnOp::new(ctx, values).get_operation(),
        &Exit::To(exit) => BrOp::new(ctx, tree[exit].block, values).get_operation(),
        Exit::Select(targets) => {
            let Some((&index, mut slots)) = values.split_first() else {
                return lost("a selecting part returns no index");
            };
            // Each exit takes its own slots after the index.
            let mut bridges = Vec::new();
            for &exit in targets {
                let exit = tree[exit].block;
                let count = exit.deref(ctx).arguments().count();
                let Some((taken, rest)) = slots.split_at_checked(count) else {
                    return lost("a selecting part returns too few slots");
                };
                slots = rest;
                let bridge = new_block(ctx);
                BrOp::new(ctx, exit, taken.to_vec())
                    .get_operation()
                    .insert_at_back(bridge, ctx);
                bridges.push(bridge);
            }
            let Some(&default) = bridges.first() else {
                return lost("a selecting part has no exits");
            };
            BrTableOp::new(ctx, index, bridges, default).get_operation()
        }
    };
    next.insert_at_back(block, ctx);
    Ok(created)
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

/// Move a part's blocks, its root's subtree first, into a new function and call it from a
/// stub. A subtree's root stays as the stub its predecessors branch to, passing its block
/// arguments on; the edges of a branch table to the roots go to a new stub, passing the table's
/// index, which the new function selects among the roots with. Returns the blocks the call
/// adds, a new stub first.
fn outline(
    ctx: &mut Context,
    function: &FuncOp,
    tree: &Tree,
    part: &Part,
    blocks: &[Ptr<BasicBlock>],
    crossing: &[Value],
    target: &Target,
) -> Result<Vec<Ptr<BasicBlock>>> {
    let root = tree[part.root].block;
    let table = part.table.as_ref().map(|t| t.branch.get_operation());
    let leading: Vec<Value> = match table {
        Some(table) => vec![table.deref(ctx).get_operand(0)],
        None => root.deref(ctx).arguments().collect(),
    };
    let forwarded = leading.len();
    let (callee, parameters, mapper) =
        new_part(ctx, function, tree, leading, blocks, crossing, target);
    let Some(copy) = mapper.lookup_block(root) else {
        return lost("an outlined part lost its root");
    };
    let entry = callee.get_entry_block(ctx);
    let arguments: Vec<Value> = (0..forwarded)
        .map(|index| entry.deref(ctx).get_argument(index))
        .collect();
    let Some(table) = table else {
        BrOp::new(ctx, copy, arguments)
            .get_operation()
            .insert_at_back(entry, ctx);
        let terminator = root.deref(ctx).get_terminator(ctx);
        if let Some(terminator) = terminator {
            Operation::erase(terminator, ctx);
        }
        let Some((_, dominated)) = blocks.split_first() else {
            return lost("an outlined part lost its root");
        };
        erase_blocks(ctx, dominated);
        let remaining: Vec<_> = root.deref(ctx).iter(ctx).collect();
        for op in remaining.into_iter().rev() {
            Operation::erase(op, ctx);
        }
        return call_part(ctx, function, tree, root, parameters, target);
    };
    let copies: Option<HashMap<_, _>> = part
        .roots()
        .map(|id| {
            let arm = tree[id].block;
            Some((arm, mapper.lookup_block(arm)?))
        })
        .collect();
    let Some(copies) = copies else {
        return lost("an outlined branch table lost an arm");
    };
    // Indices of other arms never reach the part: they take its first root.
    let mut successors: Vec<Ptr<BasicBlock>> = table
        .deref(ctx)
        .successors()
        .map(|successor| copies.get(&successor).copied().unwrap_or(copy))
        .collect();
    let (Some(default), Some(&index)) = (successors.pop(), arguments.first()) else {
        return lost("a branch table without a default");
    };
    BrTableOp::new(ctx, index, successors, default)
        .get_operation()
        .insert_at_back(entry, ctx);
    let stub = BasicBlock::new(ctx, None, vec![]);
    stub.insert_at_back(function.get_region(ctx), ctx);
    redirect(ctx, table, |successor| {
        copies.contains_key(&successor).then_some(stub)
    });
    erase_blocks(ctx, blocks);
    let mut created = vec![stub];
    created.extend(call_part(ctx, function, tree, stub, parameters, target)?);
    Ok(created)
}
