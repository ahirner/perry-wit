use super::{BitSet, Idx, Reader, subscriptions::Notify};
use std::collections::VecDeque;

impl Reader {
    fn index(self) -> usize {
        match self {
            Self::Body(id) => 2 * id.index(),
            Self::Callback(id) => 2 * id.index() + 1,
        }
    }

    pub(super) fn pending(self, work: &Worklist) -> bool {
        work.marks.contains(self.index())
    }
}

/// Readers canceled during a wave can become eligible again at the tail.
#[derive(Default)]
pub(super) struct Worklist {
    pending: VecDeque<Reader>,
    marks: BitSet,
    canceled: usize,
}

impl Notify for Worklist {
    fn insert(&mut self, job: Reader) {
        if self.marks.insert(job.index()) {
            self.pending.push_back(job);
        }
    }
}

impl Worklist {
    pub(super) fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }

    fn pack(&mut self) {
        for _ in 0..self.pending.len() {
            if let Some(job) = self.pending.pop_back()
                && self.marks.remove(job.index())
            {
                self.pending.push_front(job);
            }
        }
        self.canceled = 0;
    }

    pub(super) fn cancel(&mut self, job: Reader) {
        if self.marks.remove(job.index()) {
            self.canceled += 1;
            if self.canceled > self.pending.len() / 2 {
                self.pack();
                for &job in &self.pending {
                    self.marks.insert(job.index());
                }
            }
        }
    }

    pub(super) fn drain(&mut self, wave: &mut VecDeque<Reader>) {
        wave.clear();
        self.pack();
        std::mem::swap(&mut self.pending, wave);
    }
}

#[test]
fn pending_order_for_reactivated_readers() {
    use super::{IdxVec, InstanceId, InvocationId};

    let a = Reader::Body(IdxVec::<InstanceId, ()>::default().next_id());
    let b = Reader::Callback(IdxVec::<InvocationId, ()>::default().next_id());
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
