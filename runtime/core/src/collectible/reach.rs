use super::{Collector, Weak};
use alloc::vec::Vec;

/// Mark what is reachable, where the value of a weak entry is once its key is. Returns the
/// entries whose keys are unreachable.
pub(super) fn reach(heap: &mut Collector) -> Vec<Weak> {
    let mut pending = Vec::new();
    loop {
        heap.trace(&mut pending);
        if !settle(heap, &mut pending) {
            return pending;
        }
    }
}

/// Mark the values of entries whose keys are alive, and forget those entries. Returns whether
/// there were any.
fn settle(heap: &mut Collector, pending: &mut Vec<Weak>) -> bool {
    let waiting = pending.len();
    let mut at = 0;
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
