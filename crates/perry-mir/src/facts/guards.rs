use super::{
    Integer, Interval, MirInteger, Presence, ProgramFacts, Range, arithmetic_range, precision,
};
use crate::join::Monotone;
use crate::{
    attrs::CompareKind,
    control::CondBrOp,
    scalar::{BinaryOp, CompareOp, NumericCastOp},
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{BranchOpInterface, OneOpdInterface, OneRegionInterface},
        ops::FuncOp,
        types::FP64Type,
    },
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    linked_list::ContainsLinkedList,
    op::{Op, op_cast},
    operation::Operation,
    region::Region,
    r#type::Typed,
    utils::table::{HMap, HSet},
    value::Value,
};

/// `smaller < larger` (`strict`) or `smaller <= larger` in `target`, a branch successor
/// without other predecessors. False edges hold only for operands that are not NaN.
#[derive(Clone, Copy)]
pub(crate) struct Order {
    pub(crate) target: Ptr<BasicBlock>,
    pub(crate) smaller: Value,
    pub(crate) larger: Value,
    pub(crate) strict: bool,
}

impl Order {
    pub(super) fn constrain(
        &self,
        value: Value,
        range: Range,
        bound: impl Fn(Value) -> Range,
    ) -> Range {
        if value == self.smaller {
            range.below(bound(self.larger), self.strict)
        } else if value == self.larger {
            range.above(bound(self.smaller), self.strict)
        } else {
            range
        }
    }
}

#[derive(Default)]
pub(super) struct Orders(HMap<Value, Vec<Order>>);

impl Orders {
    pub(super) fn of(ctx: &Context, function: &FuncOp) -> Self {
        let mut orders = Self::default();
        for block in function.get_region(ctx).deref(ctx).iter(ctx) {
            if let Some(branch) = conditional_branch(ctx, block) {
                orders.add(ctx, &branch);
            }
        }
        orders
    }

    fn add(&mut self, ctx: &Context, branch: &CondBrOp) {
        for order in orders(ctx, branch).into_iter().flatten() {
            for value in [order.smaller, order.larger] {
                self.0.entry(value).or_default().push(order);
            }
        }
    }

    pub(super) fn at<'a>(
        &'a self,
        ctx: &'a Context,
        dominance: &'a mut DomInfo,
        block: Ptr<BasicBlock>,
        value: Value,
    ) -> impl Iterator<Item = Order> + 'a {
        self.0
            .get(&value)
            .into_iter()
            .flatten()
            .copied()
            .filter(move |order| dominates(ctx, dominance, order.target, block))
    }
}

fn conditional_branch(ctx: &Context, block: Ptr<BasicBlock>) -> Option<CondBrOp> {
    Operation::get_op::<CondBrOp>(block.deref(ctx).get_terminator(ctx)?, ctx)
}

/// The comparisons established by the two arms of a conditional branch.
fn orders(ctx: &Context, branch: &CondBrOp) -> [Option<Order>; 2] {
    let terminator = branch.get_operation();
    let Some(compare) = branch
        .get_operand_condition(ctx)
        .defining_op()
        .and_then(|op| Operation::get_op::<CompareOp>(op, ctx))
    else {
        return [None, None];
    };
    let operation = compare.get_operation().deref(ctx);
    let (x, y) = (operation.get_operand(0), operation.get_operand(1));
    let (smaller, larger, strict) = match compare.kind(ctx) {
        CompareKind::Lt => (x, y, true),
        CompareKind::Le => (x, y, false),
        CompareKind::Gt => (y, x, true),
        CompareKind::Ge => (y, x, false),
        CompareKind::Eq | CompareKind::Ne => return [None, None],
    };
    let [taken, fallthrough] = [0, 1].map(|edge| terminator.deref(ctx).get_successor(edge));
    [
        (taken, smaller, larger, strict),
        (fallthrough, larger, smaller, !strict),
    ]
    .map(|(target, smaller, larger, strict)| {
        (target.num_preds(ctx) == 1).then_some(Order {
            target,
            smaller,
            larger,
            strict,
        })
    })
}

/// Bounds the walk through loop-carried block arguments. Results are memoized per remaining
/// depth, so each answer is independent of query order and the walk stays polynomial.
const PRESENCE_DEPTH: u8 = 32;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Requirement {
    Boolean(bool),
    Presence(Presence),
}

/// Solved facts refined by the branch edges that dominate a use.
pub(crate) struct GuardedFacts<'a> {
    ctx: &'a Context,
    pub(crate) facts: &'a ProgramFacts,
    cache: HMap<(Ptr<BasicBlock>, Value), Range>,
    orders: Orders,
    /// The function body, whose dominator tree orders the branch edges.
    region: Ptr<Region>,
    /// The condition and the truth holding in each branch successor with a single predecessor.
    branches: HMap<Ptr<BasicBlock>, (Value, bool)>,
    states: HMap<(Ptr<BasicBlock>, Value, u8), Presence>,
    restrictions: HMap<(Value, Requirement, Value, u8), Presence>,
}

impl<'a> GuardedFacts<'a> {
    pub(crate) fn new(ctx: &'a Context, facts: &'a ProgramFacts, function: &FuncOp) -> Self {
        let mut orders = Orders::default();
        let mut branches = HMap::new();
        let region = function.get_region(ctx);
        for block in region.deref(ctx).iter(ctx) {
            let Some(branch) = conditional_branch(ctx, block) else {
                continue;
            };
            for (index, target) in branch.get_operation().deref(ctx).successors().enumerate() {
                if target.num_preds(ctx) == 1 {
                    let (condition, truth) =
                        predicate(ctx, facts, branch.get_operand_condition(ctx), index == 0);
                    branches.insert(target, (condition, truth));
                }
            }
            orders.add(ctx, &branch);
        }
        Self {
            ctx,
            facts,
            orders,
            cache: HMap::new(),
            region,
            branches,
            states: HMap::new(),
            restrictions: HMap::new(),
        }
    }

    pub(crate) fn orders_into(
        &self,
        target: Ptr<BasicBlock>,
        smaller: Value,
    ) -> impl Iterator<Item = Order> + '_ {
        let orders = self.orders.0.get(&smaller).into_iter().flatten().copied();
        orders.filter(move |order| order.target == target && order.smaller == smaller)
    }

    /// The most that the result of `op` exceeds its first operand.
    pub(crate) fn rise(&self, op: Ptr<Operation>) -> Option<i128> {
        let ctx = self.ctx;
        let result = op.deref(ctx).get_result(0);
        let operand = |i| self.facts.range(ctx, op.deref(ctx).get_operand(i));
        let (exact, rise) = if let Some(binary) = Operation::get_op::<BinaryOp>(op, ctx) {
            let (kind, lhs, rhs) = (binary.kind(ctx), operand(0), operand(1));
            (
                arithmetic_range(kind, lhs, rhs, precision(ctx, result)),
                kind.operator().rise(lhs, rhs)?,
            )
        } else if Operation::is_op::<NumericCastOp>(op, ctx) {
            (operand(0), 0)
        } else {
            return None;
        };
        holds_exactly(ctx, result, exact).then_some(rise)
    }

    /// The conditions and their truth on the branch edges into `block` and its dominators.
    fn dominating(&self, dominance: &mut DomInfo, block: Ptr<BasicBlock>) -> Vec<(Value, bool)> {
        let tree = dominance.get_dom_tree(self.ctx, self.region);
        std::iter::successors(Some(block), |block| tree.idom(block))
            .filter_map(|block| self.branches.get(&block).copied())
            .collect()
    }

    /// Possible states of the operand at a particular use.
    pub(crate) fn presence_at(
        &mut self,
        dominance: &mut DomInfo,
        block: Ptr<BasicBlock>,
        value: Value,
    ) -> Presence {
        self.states(dominance, block, value, PRESENCE_DEPTH)
    }

    /// The states `value` may hold in `block`: its declared states, narrowed through optional
    /// casts and unwraps, per-edge block arguments and the branch edges dominating `block`.
    fn states(
        &mut self,
        dominance: &mut DomInfo,
        block: Ptr<BasicBlock>,
        value: Value,
        depth: u8,
    ) -> Presence {
        let ctx = self.ctx;
        let mut states = self.facts.presence(ctx, value);
        if depth == 0 {
            return states;
        }
        if let Some(&cached) = self.states.get(&(block, value, depth)) {
            return cached;
        }
        let next = depth - 1;
        if let Some(source) = passed_through(ctx, value) {
            states = states.intersect(self.states(dominance, block, source, next));
        }
        if let Some(edges) = incoming(ctx, value) {
            let mut joined = Presence::default();
            for (predecessor, terminator, index, operand) in edges {
                let incoming = self.states(dominance, predecessor, operand, next);
                let edge = self.edge(dominance, terminator, index, operand, next);
                joined = joined.join(incoming.intersect(edge));
            }
            states = states.intersect(joined);
        }
        for (condition, truth) in self.dominating(dominance, block) {
            let allowed = self.restriction(dominance, condition, truth, value, next);
            states = states.intersect(allowed);
        }
        self.states.insert((block, value, depth), states);
        states
    }

    /// The states `value` may hold after `terminator` takes successor `index`.
    fn edge(
        &mut self,
        dominance: &mut DomInfo,
        terminator: Ptr<Operation>,
        index: usize,
        value: Value,
        depth: u8,
    ) -> Presence {
        if let Some(branch) = Operation::get_op::<CondBrOp>(terminator, self.ctx) {
            let condition = branch.get_operand_condition(self.ctx);
            self.restriction(dominance, condition, index == 0, value, depth)
        } else {
            Presence::ANY
        }
    }

    /// The states `value` may hold where `tested` holds one of `holds`: `holds` when `tested`
    /// is the same read, empty when `tested` cannot hold any of them, and for a block argument
    /// the join over the incoming values that may flow into it.
    fn test(
        &mut self,
        dominance: &mut DomInfo,
        tested: Value,
        holds: Presence,
        value: Value,
        depth: u8,
    ) -> Presence {
        let ctx = self.ctx;
        let tested = through_unwraps(ctx, tested);
        if self.facts.presence(ctx, tested).intersect(holds).is_empty() {
            return Presence::default();
        }
        if self
            .facts
            .same_read(ctx, tested, through_unwraps(ctx, value))
        {
            return holds;
        }
        self.through_argument(
            dominance,
            tested,
            Requirement::Presence(holds),
            value,
            depth,
        )
    }

    /// For a block argument, join over its incoming edges the states of `value` at each
    /// predecessor, narrowed by the edge and the requirement on the incoming value.
    /// [`Presence::ANY`] for any other value or once `depth` is spent.
    fn through_argument(
        &mut self,
        dominance: &mut DomInfo,
        argument: Value,
        required: Requirement,
        value: Value,
        depth: u8,
    ) -> Presence {
        let ctx = self.ctx;
        let key = (argument, required, value, depth);
        if let Some(&cached) = self.restrictions.get(&key) {
            return cached;
        }
        let (Some(next), Some(edges)) = (depth.checked_sub(1), incoming(ctx, argument)) else {
            return Presence::ANY;
        };
        let mut joined = Presence::default();
        for (predecessor, terminator, index, operand) in edges {
            let allowed = match required {
                Requirement::Presence(holds) => self.test(dominance, operand, holds, value, next),
                Requirement::Boolean(truth) => {
                    let (tested, required) = predicate(ctx, self.facts, operand, truth);
                    if self
                        .dominating(dominance, predecessor)
                        .into_iter()
                        .any(|(guard, holds)| guard == tested && holds != required)
                    {
                        continue;
                    }
                    self.restriction(dominance, operand, truth, value, next)
                }
            };
            if allowed.is_empty() {
                continue;
            }
            let candidate = self.states(dominance, predecessor, value, next);
            let edge = self.edge(dominance, terminator, index, value, next);
            joined = joined.join(candidate.intersect(allowed).intersect(edge));
        }
        self.restrictions.insert(key, joined);
        joined
    }

    /// The states `value` may hold where `condition` is `truth`: [`Presence::ANY`] when the
    /// condition says nothing about `value`, empty where the condition cannot be `truth`.
    fn restriction(
        &mut self,
        dominance: &mut DomInfo,
        condition: Value,
        truth: bool,
        value: Value,
        depth: u8,
    ) -> Presence {
        if depth == 0 {
            return Presence::ANY;
        }
        let ctx = self.ctx;
        let (condition, truth) = predicate(ctx, self.facts, condition, truth);
        if let Range::Bounds(Interval { lower, upper }) = self.facts.range(ctx, condition)
            && lower == upper
        {
            if (lower != 0) == truth {
                Presence::ANY
            } else {
                Presence::default()
            }
        } else if let Some(op) = condition.defining_op()
            && let Some(test) = Operation::get_op::<crate::IsAbsentOp>(op, ctx)
        {
            let holds = Presence::test(test.states(ctx), truth);
            self.test(dominance, test.get_operand(ctx), holds, value, depth - 1)
        } else {
            // A boolean block argument (`&&`, `||`): join what each feasible incoming edge allows.
            self.through_argument(
                dominance,
                condition,
                Requirement::Boolean(truth),
                value,
                depth,
            )
        }
    }

    pub(crate) fn at(
        &mut self,
        dominance: &mut DomInfo,
        consumer: Ptr<Operation>,
        value: Value,
    ) -> Option<Interval> {
        let block = consumer.deref(self.ctx).get_parent_block()?;
        self.range(dominance, block, value, 32).interval()
    }

    fn range(
        &mut self,
        dominance: &mut DomInfo,
        block: Ptr<BasicBlock>,
        value: Value,
        depth: u8,
    ) -> Range {
        if let Some(range) = self.cache.get(&(block, value)) {
            return *range;
        }
        let ctx = self.ctx;
        let mut range = self.facts.range(ctx, value);
        if depth > 0
            && let Some(op) = value.defining_op()
        {
            let operand = |i| op.deref(ctx).get_operand(i);
            let derived = if let Some(binary) = Operation::get_op::<BinaryOp>(op, ctx) {
                let lhs = self.range(dominance, block, operand(0), depth - 1);
                let rhs = self.range(dominance, block, operand(1), depth - 1);
                arithmetic_range(binary.kind(ctx), lhs, rhs, precision(ctx, value))
            } else if Operation::get_op::<NumericCastOp>(op, ctx).is_some() {
                self.range(dominance, block, operand(0), depth - 1)
            } else {
                Range::Unknown
            };
            if holds_exactly(ctx, value, derived) {
                range = range.intersect(derived);
            }
        }
        // Bounds for both operands exclude NaN, including on a false edge.
        if matches!(self.facts.range(ctx, value), Range::Bounds(_)) {
            for order in self.orders.at(ctx, dominance, block, value) {
                range = order.constrain(value, range, |bound| self.facts.range(ctx, bound));
            }
        }
        self.cache.insert((block, value), range);
        range
    }
}

fn holds_exactly(ctx: &Context, value: Value, result: Range) -> bool {
    let ty = value.get_type(ctx);
    if ty.deref(ctx).is::<FP64Type>() {
        result.fits_exact_number()
    } else {
        Integer::from_type(ctx, ty).is_some_and(|domain| result.fits(domain))
    }
}

fn predicate(
    ctx: &Context,
    facts: &ProgramFacts,
    mut condition: Value,
    mut truth: bool,
) -> (Value, bool) {
    while let Some(compare) = condition
        .defining_op()
        .and_then(|op| Operation::get_op::<CompareOp>(op, ctx))
    {
        let equal = match compare.kind(ctx) {
            CompareKind::Eq => truth,
            CompareKind::Ne => !truth,
            _ => break,
        };
        let Some((left, right)) = compared(ctx, &compare) else {
            break;
        };
        let Some((tested, constant)) =
            [(left, right), (right, left)]
                .into_iter()
                .find_map(|(tested, constant)| {
                    let Range::Bounds(Interval { lower, upper }) = facts.range(ctx, constant)
                    else {
                        return None;
                    };
                    (crate::scalar::is_bool(ctx, tested)
                        && crate::optional::absence(ctx, constant.get_type(ctx)).is_none()
                        && lower == upper
                        && (lower == 0 || lower == 1))
                        .then_some((tested, lower != 0))
                })
        else {
            break;
        };
        condition = tested;
        truth = constant == equal;
    }
    (condition, truth)
}

fn dominates(
    ctx: &Context,
    dominance: &mut DomInfo,
    target: Ptr<BasicBlock>,
    block: Ptr<BasicBlock>,
) -> bool {
    target == block || dominance.block_strictly_dominates_block(ctx, target, block)
}

/// The two operands of `compare`.
fn compared(ctx: &Context, compare: &CompareOp) -> Option<(Value, Value)> {
    let operation = compare.get_operation().deref(ctx);
    let mut operands = operation.operands();
    Some((operands.next()?, operands.next()?))
}

/// The source of `value` when an unwrap or optional cast defines it.
fn passed_through(ctx: &Context, value: Value) -> Option<Value> {
    let op = value.defining_op()?;
    if let Some(unwrap) = Operation::get_op::<crate::UnwrapOp>(op, ctx) {
        return Some(unwrap.get_operand(ctx));
    }
    Operation::get_op::<crate::OptionalCastOp>(op, ctx).map(|cast| cast.get_operand(ctx))
}

/// The value an unwrap or optional cast passes through unchanged.
fn through_unwraps(ctx: &Context, mut value: Value) -> Value {
    while let Some(source) = passed_through(ctx, value) {
        value = source;
    }
    value
}

/// An edge into a block: predecessor, its terminator, the successor index, and the operand.
type Edge = (Ptr<BasicBlock>, Ptr<Operation>, usize, Value);

/// Operands reaching a block argument. A function parameter or unknown branch supplies no proof.
fn incoming(ctx: &Context, value: Value) -> Option<Vec<Edge>> {
    let uses = value.defining_block()?.uses(ctx);
    if uses.is_empty() {
        return None;
    }
    let argument = value.find_index(ctx);
    uses.into_iter()
        .map(|edge| {
            let terminator = edge.user_op();
            let operation = Operation::get_op_dyn(terminator, ctx);
            let branch = op_cast::<dyn BranchOpInterface>(&*operation)?;
            let index = edge.find_index(ctx);
            let position = branch.successor_operand_range(ctx, index).nth(argument)?;
            let op = terminator.deref(ctx);
            Some((
                op.get_parent_block()?,
                terminator,
                index,
                op.get_operand(position),
            ))
        })
        .collect()
}

/// What `value` is at the end of each predecessor of `block`.
pub(crate) fn before_entry(
    ctx: &Context,
    block: Ptr<BasicBlock>,
    value: Value,
) -> Option<Vec<(Ptr<BasicBlock>, Value)>> {
    if value.defining_block() != Some(block) {
        let predecessors = block.preds(ctx);
        return Some(predecessors.into_iter().map(|from| (from, value)).collect());
    }
    let edges = incoming(ctx, value)?;
    Some(
        edges
            .into_iter()
            .map(|(from, _, _, operand)| (from, operand))
            .collect(),
    )
}

/// Join properties of definitions reachable before slot promotion.
pub(crate) fn join_origins<T>(
    ctx: &Context,
    value: Value,
    leaf: impl Fn(Ptr<Operation>) -> Option<T>,
    join: impl Fn(T, T) -> Option<T>,
) -> Option<T> {
    let mut seen = HSet::new();
    let mut pending = vec![value];
    let mut common = None;
    while let Some(value) = pending.pop() {
        if !seen.insert(value) {
            continue;
        }
        if value.defining_block().is_some() {
            let edges = incoming(ctx, value)?;
            pending.extend(edges.into_iter().map(|(_, _, _, operand)| operand));
            continue;
        }
        let op = value.defining_op()?;
        if let Some(source) = passed_through(ctx, value) {
            pending.push(source);
        } else if let Some(wrap) = Operation::get_op::<crate::WrapOp>(op, ctx) {
            pending.push(wrap.get_operand(ctx));
        } else if let Some(load) = Operation::get_op::<crate::LoadOp>(op, ctx) {
            let slot = load.slot(ctx);
            for use_ in slot.uses(ctx) {
                let user = use_.user_op();
                if Operation::get_op::<crate::LoadOp>(user, ctx).is_none() {
                    let store = Operation::get_op::<crate::StoreOp>(user, ctx)?;
                    if store.slot(ctx) != slot {
                        return None;
                    }
                    pending.push(store.value(ctx));
                }
            }
        } else {
            let fact = leaf(op)?;
            common = Some(match common {
                Some(previous) => join(previous, fact)?,
                None => fact,
            });
        }
    }
    common
}
