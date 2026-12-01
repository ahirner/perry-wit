//! Root frame plan of one activation: a slot per reference live at a safe point.
//!
//! Slots follow SSA interference: blocks in reverse postorder visit every definition after the
//! definitions of the values live there, so a new value takes the lowest slot no live value
//! holds. A reference is stored where it is defined. Its slot turns stale where the reference
//! dies: after its last use in a block, or on an edge into a block where it is not live. A stale
//! slot is zeroed at the next safe point of its block, or before the block's terminator, unless
//! a later definition takes it over first; so at a safe point every slot is zero or holds a
//! reference defined on the path taken and still live. Two values live at one point never share
//! a slot, so zeroing a stale slot never drops a live reference.
use perry_mir::{LiveSet, LiveValues};
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{op_interfaces::OneRegionInterface, ops::FuncOp},
    context::{Context, Ptr},
    linked_list::ContainsLinkedList,
    operation::Operation,
    value::Value,
};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub(crate) struct RootFrame {
    slots: HashMap<Value, u32>,
    size: u32,
    /// Slots that may hold a dead reference at the lowering position, in ascending order.
    stale: Vec<u32>,
}

impl RootFrame {
    /// Plan the frame of `mir`: `safe` selects the safe points, and `rooted` the values live at
    /// them that need a slot.
    pub(crate) fn plan(
        ctx: &Context,
        live: &LiveValues,
        mir: &FuncOp,
        safe: impl Fn(Ptr<Operation>) -> bool,
        rooted: impl Fn(Value) -> Result<bool>,
    ) -> Result<Self> {
        let region = mir.get_region(ctx);
        let blocks: Vec<_> = pliron::graph::traversals::region::DFSTraversal::new(ctx, &region)
            .reverse_post_order()
            .collect();
        let mut needed = HashSet::new();
        for &block in &blocks {
            for op in block.deref(ctx).iter(ctx).filter(|&op| safe(op)) {
                for value in live.before(op).values() {
                    if rooted(value)? {
                        needed.insert(value);
                    }
                }
            }
        }
        let mut frame = Self::default();
        let mut held = Vec::new();
        for &block in blocks.iter().filter(|_| !needed.is_empty()) {
            let ops: Vec<_> = block.deref(ctx).iter(ctx).collect();
            // Block arguments are defined before the first op, and every block ends in one.
            let arguments = ops
                .first()
                .map(|&first| (live.before(first), block.deref(ctx).arguments().collect()));
            let results = ops
                .iter()
                .map(|&op| (live.after(op), op.deref(ctx).results().collect::<Vec<_>>()));
            for (live, defined) in arguments.into_iter().chain(results) {
                let defined: Vec<_> = defined.into_iter().filter(|v| needed.contains(v)).collect();
                if !defined.is_empty() {
                    frame.assign(live, &defined, &mut held)?;
                }
            }
        }
        Ok(frame)
    }

    /// Frame size in slots.
    pub(crate) fn size(&self) -> u32 {
        self.size
    }

    /// Give each of `defined` the lowest slot that no other value in `live` holds.
    fn assign(&mut self, live: LiveSet<'_>, defined: &[Value], held: &mut Vec<bool>) -> Result<()> {
        held.clear();
        held.resize(self.size as usize, false);
        for value in live.values().filter(|value| !defined.contains(value)) {
            if let Some(taken) = self
                .slots
                .get(&value)
                .and_then(|&slot| held.get_mut(slot as usize))
            {
                *taken = true;
            }
        }
        for &value in defined {
            let index = held.iter().position(|&taken| !taken).unwrap_or(held.len());
            match held.get_mut(index) {
                Some(taken) => *taken = true,
                None => held.push(true),
            }
            let Ok(slot) = u32::try_from(index) else {
                bail_internal!("a root frame exceeds {} slots", u32::MAX);
            };
            self.size = self.size.max(slot + 1);
            self.slots.insert(value, slot);
        }
        Ok(())
    }

    fn mark_stale(&mut self, slot: u32) {
        if let Err(position) = self.stale.binary_search(&slot) {
            self.stale.insert(position, slot);
        }
    }

    /// Start lowering `block`: references live after a predecessor's terminator and not on
    /// entry die on that edge.
    pub(crate) fn enter(&mut self, ctx: &Context, live: &LiveValues, block: Ptr<BasicBlock>) {
        self.stale.clear();
        let Some(first) = block.deref(ctx).get_head() else {
            return;
        };
        if self.slots.is_empty() {
            return;
        }
        let entry = live.before(first);
        for predecessor in block.preds(ctx) {
            let Some(terminator) = predecessor.deref(ctx).get_tail() else {
                continue;
            };
            for value in live.after(terminator).values() {
                if let Some(&slot) = self.slots.get(&value)
                    && !entry.contains(&value)
                {
                    self.mark_stale(slot);
                }
            }
        }
    }

    /// Whether `value` has a slot.
    pub(crate) fn holds(&self, value: &Value) -> bool {
        self.slots.contains_key(value)
    }

    /// The slot of `value`, just defined, which now holds a live reference.
    pub(crate) fn define(&mut self, value: &Value) -> Option<u32> {
        let slot = *self.slots.get(value)?;
        self.stale.retain(|&stale| stale != slot);
        Some(slot)
    }

    /// After an op, at `after`: the references it used last leave stale slots.
    pub(crate) fn retire(&mut self, after: LiveSet<'_>) {
        for value in after.ending() {
            if let Some(&slot) = self.slots.get(&value) {
                self.mark_stale(slot);
            }
        }
    }

    /// At a safe point or before a terminator: the stale slots to zero.
    pub(crate) fn flush(&mut self) -> std::vec::Drain<'_, u32> {
        self.stale.drain(..)
    }
}
