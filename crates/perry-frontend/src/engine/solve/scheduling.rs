use super::{BitSet, Reader};
use std::collections::VecDeque;

pub(super) struct Worklist {
    pending: VecDeque<Reader>,
    marks: BitSet,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Worklist {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.sound(),out@ =~= ISet::empty()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: BitSet::default(),
        }
    }
}

impl Worklist {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.insert(job), old(self).sound() ==> final(self).sound()))]
    pub(super) fn insert(&mut self, job: Reader) {
        if self.marks.insert(job.index()) {
            proof_decl! {
                if old(self).sound() {assert(!self.pending@.contains(job));}
            }
            self.pending.push_back(job);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).sound(),
        ensures final(self).sound(), old(self).fifo(*final(self), out),
        match out {
            Some(r) => old(self)@.contains(r) && final(self)@ =~= old(self)@.remove(r),
            None => old(self)@ =~= ISet::<Reader>::empty() && final(self)@ == old(self)@,
        }
    ))]
    pub(super) fn take(&mut self) -> Option<Reader> {
        let Some(job) = self.pending.pop_front() else {
            proof_decl! {
                assert forall |r:Reader| !#[trigger] old(self)@.contains(r) by {
                    assert(!old(self).pending@.contains(r));
                }
            }
            return None;
        };
        proof_decl! {
            assert(old(self).pending@.contains(job));
            assert(self.pending@ =~= old(self).pending@.subrange(1,old(self).pending@.len() as int));
        }
        self.marks.remove(job.index());
        Some(job)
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
        work.insert(b);
    }
    assert_eq!(work.take(), Some(a));
    work.insert(a);
    assert_eq!(work.take(), Some(b));
    assert_eq!(work.take(), Some(a));
    assert_eq!(work.take(), None);
    work.insert(a);
    assert_eq!(work.take(), Some(a));
    assert_eq!(work.take(), None);
}
