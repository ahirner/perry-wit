use super::{BitSet, Reader};
use std::collections::VecDeque;

impl Reader {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires work.sound(), returns work@.contains(self)))]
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

impl Worklist {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.insert(job), old(self).sound() ==> final(self).sound()))]
    pub(super) fn insert(&mut self, job: Reader) {
        if self.marks.insert(job.index()) {
            self.pending.push_back(job);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    pub(super) fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).coherent(), ensures final(self).listed(old(self)@), final(self).marks@ == Set::<usize>::empty()))]
    fn pack(&mut self) {
        #[cfg_attr(verus_keep_ghost, verus_spec(k => invariant old(self).rotated(*self, k.index@ as int)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures final(self).sound(), final(self)@ =~= old(self)@.remove(job)))]
    pub(super) fn cancel(&mut self, job: Reader) {
        if self.marks.remove(job.index()) {
            self.canceled += 1;
            if self.canceled > self.pending.len() / 2 {
                self.pack();
                #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant self.listed(old(self)@.remove(job)), self.restored(it.index@ as int)))]
                for &live in self.pending.iter() {
                    self.marks.insert(live.index());
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures final(self).sound(), final(self)@ =~= Set::<Reader>::empty(), final(wave)@.no_duplicates(), final(wave)@.to_set() == old(self)@))]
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
