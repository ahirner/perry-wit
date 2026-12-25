use super::{Collector, Weak};
use alloc::vec::Vec;

/// Mark what is reachable, where the value of a weak entry is once its key is. Returns the
/// entries whose keys are unreachable.
#[cfg_attr(verus_keep_ghost, verus_spec(dead => requires old(heap)@.scanned =~= Set::empty(), ensures old(heap)@.reaches(final(heap)@), closed(final(heap)@.marked), forall |i: int| 0 <= i < dead@.len() ==> !alive(final(heap)@.marked, (#[trigger] dead@[i])@.0), forall |o: usize, e: (usize, usize)| #[trigger] final(heap)@.marked.contains(o) && #[trigger] weak(o).contains(e) && !alive(final(heap)@.marked, e.0) ==> waits(dead@, e)))]
pub(super) fn reach(heap: &mut Collector) -> Vec<Weak> {
    let mut pending = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(heap)@.reaches(heap@), heap@.holds(pending@), decreases heap@.unseen + pending@.len()))]
    loop {
        heap.trace(&mut pending);
        if !settle(heap, &mut pending) {
            return pending;
        }
    }
}

/// Mark the values of entries whose keys are alive, and forget those entries. Returns whether
/// there were any.
#[cfg_attr(verus_keep_ghost, verus_spec(found => requires old(heap)@.holds(old(pending)@), ensures old(heap)@.settles(final(heap)@, old(pending)@, final(pending)@, final(pending)@.len() as int), found == (final(pending)@.len() < old(pending)@.len())))]
fn settle(heap: &mut Collector, pending: &mut Vec<Weak>) -> bool {
    let waiting = pending.len();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(heap)@.settles(heap@, old(pending)@, pending@, at as int), decreases pending@.len() - at))]
    while at < pending.len() {
        if heap.lives(pending[at].key()) {
            heap.mark(pending[at].value());
            pending.swap_remove(at);
        } else {
            at += 1;
        }
    }
    pending.len() < waiting
}
