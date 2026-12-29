use super::{BitSet, Idx, InstanceId};
use std::collections::VecDeque;

/// Readers canceled during a wave can become eligible again at the tail.
#[derive(Default)]
pub(super) struct Worklist {
    pending: VecDeque<InstanceId>,
    marks: BitSet,
    canceled: usize,
}

impl Worklist {
    pub(super) fn insert(&mut self, job: InstanceId) {
        if self.marks.insert(job.index()) {
            self.pending.push_back(job);
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }

    fn pack(&mut self) {
        for _ in 0..self.pending.len() {
            let Some(job) = self.pending.pop_back() else {
                continue;
            };
            if self.marks.remove(job.index()) {
                self.pending.push_front(job);
            }
        }
        self.canceled = 0;
    }

    pub(super) fn cancel(&mut self, job: InstanceId) {
        if self.marks.remove(job.index()) {
            self.canceled += 1;
            if self.canceled > self.pending.len() / 2 {
                self.pack();
                for &live in self.pending.iter() {
                    self.marks.insert(live.index());
                }
            }
        }
    }

    pub(super) fn drain(&mut self, wave: &mut VecDeque<InstanceId>) {
        wave.clear();
        self.pack();
        std::mem::swap(&mut self.pending, wave);
    }
}

#[test]
fn pending_order_for_reactivated_readers() {
    let mut ids = super::IdxVec::<InstanceId, ()>::default();
    let [a, b] = [(); 2].map(|()| ids.push(()));
    let mut work = Worklist::default();
    work.insert(a);
    work.insert(b);
    for _ in 0..4096 {
        work.insert(a);
        work.cancel(a);
        work.cancel(a);
        work.insert(a);
    }
    assert!(work.pending.len() <= 4, "queue retained canceled visits");
    let mut wave = VecDeque::new();
    work.drain(&mut wave);
    assert_eq!(wave, [b, a]);
    assert!(work.is_empty());
    work.insert(a);
    work.drain(&mut wave);
    assert_eq!(wave, [a], "drain left the reader marked");
}
