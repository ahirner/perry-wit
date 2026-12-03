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
use std::collections::HashMap;

#[derive(Default)]
pub(crate) struct RootFrame {
    /// The slot of each value that needs one, assigned while planning: the one map from values
    /// to positions.
    slots: HashMap<Value, Option<u32>>,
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
        let mut frame = Self::default();
        for &block in &blocks {
            for op in block.deref(ctx).iter(ctx).filter(|&op| safe(op)) {
                for value in live.before(op).values() {
                    if !frame.slots.contains_key(&value) && rooted(value)? {
                        frame.slots.insert(value, None);
                    }
                }
            }
        }
        if frame.slots.is_empty() {
            return Ok(frame);
        }
        let (mut held, mut defined) = (Vec::new(), Vec::new());
        for &block in &blocks {
            // Block arguments are defined before the first op, and every block ends in one.
            let Some(first) = block.deref(ctx).get_head() else {
                continue;
            };
            defined.clear();
            defined.extend(
                block
                    .deref(ctx)
                    .arguments()
                    .filter(|v| frame.slots.contains_key(v)),
            );
            frame.assign(live.before(first), &defined, &mut held)?;
            for op in block.deref(ctx).iter(ctx) {
                defined.clear();
                defined.extend(
                    op.deref(ctx)
                        .results()
                        .filter(|v| frame.slots.contains_key(v)),
                );
                frame.assign(live.after(op), &defined, &mut held)?;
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
        if defined.is_empty() {
            return Ok(());
        }
        held.clear();
        held.resize(self.size as usize, false);
        for value in live.values().filter(|value| !defined.contains(value)) {
            if let Some(taken) = self
                .slot(&value)
                .and_then(|slot| held.get_mut(slot as usize))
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
            self.slots.insert(value, Some(slot));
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
        self.slots.get(value).copied().flatten()
    }

    /// `slot` now holds a live reference, just defined.
    pub(crate) fn define(&mut self, slot: u32) {
        self.stale.retain(|&stale| stale != slot);
    }

    /// After an op, at `after`: the references it used last leave stale slots.
    pub(crate) fn retire(&mut self, after: LiveSet<'_>) {
        if self.slots.is_empty() {
            return;
        }
        for value in after.ending() {
            if let Some(slot) = self.slot(&value) {
                self.mark_stale(slot);
            }
        }
    }

    /// At a safe point or before a terminator: the stale slots to zero.
    pub(crate) fn flush(&mut self) -> Vec<u32> {
        std::mem::take(&mut self.stale)
    }
}
