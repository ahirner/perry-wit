//! Block-local live intervals, traced from SSA uses back to their definitions.
use pliron::{
    basic_block::BasicBlock,
    builtin::op_interfaces::OneRegionInterface,
    context::{Context, Ptr},
    linked_list::ContainsLinkedList,
    operation::Operation,
    pass::{Analysis, AnalysisManager},
    result::Result,
    utils::table::HMap,
    value::Value,
};
use std::{collections::HashMap, ops::Range};

/// Position 0 is the incoming edge, 1 defines block arguments, and operation positions
/// start at 2. Each half-open interval ends at the last use or continues to a successor.
#[derive(Default)]
pub struct LiveValues {
    positions: HMap<Ptr<Operation>, (usize, u32)>,
    blocks: HMap<Ptr<BasicBlock>, usize>,
    intervals: Vec<Vec<(Value, Range<u32>)>>,
}

#[derive(Clone, Copy)]
pub struct LiveSet<'a> {
    intervals: &'a [(Value, Range<u32>)],
    position: u32,
}

impl<'a> LiveSet<'a> {
    /// Live values in definition order.
    pub fn values(self) -> impl Iterator<Item = Value> + 'a {
        self.intervals
            .iter()
            .filter_map(move |(value, range)| range.contains(&self.position).then_some(*value))
    }

    pub fn contains(self, value: &Value) -> bool {
        self.values().any(|live| live == *value)
    }
}

impl LiveValues {
    fn at(&self, block: usize, position: u32) -> LiveSet<'_> {
        LiveSet {
            intervals: &self.intervals[block],
            position,
        }
    }

    /// Values that die in `block` paired with the zero-based operation index of their last use.
    pub fn last_uses(&self, block: Ptr<BasicBlock>) -> impl Iterator<Item = (usize, Value)> + '_ {
        self.intervals(block)
            .iter()
            .filter(|(_, range)| range.end != u32::MAX)
            .map(|(value, range)| ((range.end - 2) as usize, *value))
    }

    pub fn after(&self, operation: Ptr<Operation>) -> LiveSet<'_> {
        let (block, position) = self.positions[&operation];
        self.at(block, position)
    }

    pub fn before(&self, operation: Ptr<Operation>) -> LiveSet<'_> {
        let (block, position) = self.positions[&operation];
        self.at(block, position - 1)
    }

    pub fn on_entry(&self, block: Ptr<BasicBlock>, value: Value) -> bool {
        self.at(self.blocks[&block], 0).contains(&value)
    }

    /// Emit intervals in definition order. Folded operations run at their sole user in the same block.
    pub fn scheduled(
        ctx: &Context,
        blocks: &[Ptr<BasicBlock>],
        consumer: impl Fn(Ptr<Operation>) -> Option<Ptr<Operation>>,
    ) -> Self {
        let mut live = Self::default();
        live.add_function(ctx, blocks, consumer);
        live
    }

    fn intervals(&self, block: Ptr<BasicBlock>) -> &[(Value, Range<u32>)] {
        &self.intervals[self.blocks[&block]]
    }

    // A region can list blocks out of dominance order. Handle live-ins first,
    // then definitions in program order. A last use precedes the result store.
    fn ordered(&self, block: Ptr<BasicBlock>) -> impl Iterator<Item = &(Value, Range<u32>)> {
        let spans = self.intervals(block);
        spans
            .iter()
            .filter(|(_, r)| r.start == 0)
            .chain(spans.iter().filter(|(_, r)| r.start > 0))
    }

    /// Values live immediately before at least one selected operation.
    pub fn across(
        &self,
        ctx: &Context,
        block: Ptr<BasicBlock>,
        safe: impl Fn(Ptr<Operation>) -> bool,
    ) -> impl Iterator<Item = Value> {
        let mut points = (1..)
            .zip(block.deref(ctx).iter(ctx))
            .filter_map(move |(p, op)| safe(op).then_some(p))
            .peekable();
        self.ordered(block).filter_map(move |(v, r)| {
            while points.next_if(|p| *p < r.start).is_some() {}
            points.peek().is_some_and(|p| *p < r.end).then_some(*v)
        })
    }

    /// Blocks must be in reverse postorder. Prefer a move partner, then the
    /// lowest free slot of the same kind. Return the final slot count.
    pub fn assign<K: Eq>(
        &self,
        blocks: &[Ptr<BasicBlock>],
        slots: &mut HashMap<Value, u32>,
        classes: &mut Vec<K>,
        hints: &HashMap<Value, Vec<Value>>,
        needed: impl Fn(Value) -> bool,
        class: impl Fn(Value) -> Option<K>,
    ) -> Option<u32> {
        let mut until = vec![0; classes.len()];
        for &block in blocks {
            until.fill(0);
            for (value, range) in self.ordered(block) {
                if let Some(&slot) = slots.get(value) {
                    until[slot as usize] = range.end;
                    continue;
                }
                if !needed(*value) {
                    continue;
                }
                let kind = class(*value)?;
                let free = |&i: &usize| until[i] <= range.start && classes[i] == kind;
                let slot = hints
                    .get(value)
                    .into_iter()
                    .flatten()
                    .filter_map(|other| slots.get(other).map(|&i| i as usize))
                    .find(free)
                    .or_else(|| (0..until.len()).find(free))
                    .unwrap_or_else(|| {
                        classes.push(kind);
                        until.push(0);
                        until.len() - 1
                    });
                until[slot] = range.end;
                slots.insert(*value, u32::try_from(slot).ok()?);
            }
        }
        classes.len().try_into().ok()
    }

    fn add_function(
        &mut self,
        ctx: &Context,
        blocks: &[Ptr<BasicBlock>],
        consumer: impl Fn(Ptr<Operation>) -> Option<Ptr<Operation>>,
    ) {
        let first = self.intervals.len();
        let mut definitions = Vec::new();
        for (id, &block) in blocks.iter().enumerate() {
            self.blocks.insert(block, first + id);
            definitions.extend(block.deref(ctx).arguments().map(|arg| (arg, id, 1)));
            for (position, op) in (2..).zip(block.deref(ctx).iter(ctx)) {
                self.positions.insert(op, (first + id, position));
                definitions.extend(op.deref(ctx).results().map(|result| (result, id, position)));
            }
        }
        let predecessors: Vec<Vec<_>> = blocks
            .iter()
            .map(|b| {
                b.preds(ctx)
                    .into_iter()
                    .filter_map(|p| self.blocks.get(&p).map(|id| id - first))
                    .collect()
            })
            .collect();
        self.intervals.resize_with(first + blocks.len(), Vec::new);
        let intervals = &mut self.intervals[first..];
        let mut work = Vec::new();
        for (value, definition, position) in definitions.into_iter().rev() {
            // Users precede their operands in this traversal. A nested tree therefore
            // inherits its outer statement's position without another walk.
            if let Some(op) = value.defining_op()
                && let Some(user) = consumer(op)
            {
                self.positions.insert(op, self.positions[&user]);
                continue;
            }
            work.extend(value.uses(ctx).into_iter().filter_map(|usage| {
                let &(block, end) = self.positions.get(&usage.user_op())?;
                Some((block - first, end))
            }));
            while let Some((block, end)) = work.pop() {
                let ranges = &mut intervals[block];
                if let Some((last, range)) = ranges.last_mut()
                    && *last == value
                {
                    range.end = range.end.max(end);
                    continue;
                }
                let start = if block == definition { position } else { 0 };
                ranges.push((value, start..end));
                if block != definition {
                    work.extend(predecessors[block].iter().map(|&pred| (pred, u32::MAX)));
                }
            }
        }
        for spans in intervals {
            spans.reverse();
        }
    }
}

impl Analysis for LiveValues {
    fn name(&self) -> &str {
        "ssa-live-values"
    }

    fn compute(
        root: Ptr<Operation>,
        ctx: &Context,
        _analyses: &mut AnalysisManager,
    ) -> Result<Self> {
        let mut result = Self::default();
        for function in crate::functions(root, ctx) {
            let blocks: Vec<_> = function.get_region(ctx).deref(ctx).iter(ctx).collect();
            result.add_function(ctx, &blocks, |_| None);
        }
        Ok(result)
    }
}
