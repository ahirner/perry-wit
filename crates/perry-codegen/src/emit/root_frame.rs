//! Root frame plan of one activation: a slot per reference live at a safe point.
//!
//! Slots follow SSA interference: blocks in reverse postorder visit every definition after the
//! definitions of the values live there, so a new value takes the lowest slot no live value
//! holds. A reference is stored where it is defined. Its slot turns stale where the reference
//! dies: after its last use in a block, or on an edge into a block where it is not live. A stale
//! slot is zeroed at the next safe point of its block, or as control leaves for another block, unless
//! a later definition takes it over first; so at a safe point every slot is zero or holds a
//! reference defined on the path taken and still live. Two values live at one point never share
//! a slot, so zeroing a stale slot never drops a live reference.

use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{op_interfaces::OneRegionInterface, ops::FuncOp},
    context::{Context, Ptr},
    linked_list::ContainsLinkedList,
    operation::Operation,
    value::Value,
};
use pliron_control::liveness::LiveValues;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub(crate) struct RootFrame {
    slots: HashMap<Value, u32>,
    size: u32,
    /// Stale slots, in descending order so that stores consume the lowest slots first.
    stale: Vec<u32>,
    /// Rooted last uses in the current block, with the next operation at the end.
    last_uses: Vec<(usize, u32)>,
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
        let mut required = HashSet::new();
        for &block in &blocks {
            for value in live.across(ctx, block, &safe) {
                if !required.contains(&value) && rooted(value)? {
                    required.insert(value);
                }
            }
        }
        let mut frame = Self::default();
        if !required.is_empty() {
            let Some(size) = live.assign(
                &blocks,
                &mut frame.slots,
                &mut Vec::new(),
                &HashMap::new(),
                |v| required.contains(&v),
                |_| Some(()),
            ) else {
                bail_internal!("a root frame exceeds {} slots", u32::MAX);
            };
            frame.size = size;
        }
        Ok(frame)
    }

    /// Frame size in slots.
    pub(crate) fn size(&self) -> u32 {
        self.size
    }

    fn mark_stale(&mut self, slot: u32) {
        if let Err(position) = self.stale.binary_search_by(|prior| slot.cmp(prior)) {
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
        self.last_uses.clear();
        self.last_uses.extend(
            live.last_uses(block)
                .filter_map(|(index, value)| Some((index, *self.slots.get(&value)?))),
        );
        self.last_uses.sort_unstable_by(|a, b| b.cmp(a));
        let entry = live.before(first);
        for predecessor in block.preds(ctx) {
            let Some(terminator) = predecessor.deref(ctx).get_tail() else {
                continue;
            };
            for value in live.after(terminator).values() {
                if let Some(slot) = self.slot(&value)
                    && !entry.contains(&value)
                {
                    self.mark_stale(slot);
                }
            }
        }
    }

    /// The slot of `value`, if it needs one.
    pub(crate) fn slot(&self, value: &Value) -> Option<u32> {
        self.slots.get(value).copied()
    }

    /// `slot` now holds a live reference, just defined.
    pub(crate) fn define(&mut self, slot: u32) {
        self.stale.retain(|&stale| stale != slot);
    }

    /// Mark the slots whose final use is at this operation.
    pub(crate) fn retire(&mut self, index: usize) {
        while let Some((_, slot)) = self.last_uses.pop_if(|(end, _)| *end == index) {
            self.mark_stale(slot);
        }
    }

    /// The next slot to clear and whether the same store can clear its neighbor.
    pub(crate) fn next_clear(&mut self) -> Option<(u32, bool)> {
        let slot = self.stale.pop()?;
        let paired = self.stale.pop_if(|next| *next == slot + 1).is_some();
        Some((slot, paired))
    }
}
