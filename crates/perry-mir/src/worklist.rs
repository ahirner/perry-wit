use pliron::utils::table::HSet;
use std::collections::VecDeque;
use std::hash::Hash;

#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(T))]
pub struct Worklist<T> {
    pending: VecDeque<T>,
    marks: HSet<T>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Eq + Hash + Copy> Default for Worklist<T> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.sound(),out.order().len()==0,out@ =~= ISet::empty()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: HSet::default(),
        }
    }
}

impl<T: Eq + Hash + Copy> Worklist<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.insert(job), old(self).sound() ==> final(self).sound() && final(self).order()==with(old(self).order(), Some(job))))]
    pub fn insert(&mut self, job: T) {
        if self.marks.insert(job) {
            #[cfg(verus_keep_ghost)]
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
            None => old(self)@ =~= ISet::<T>::empty() && final(self)@ == old(self)@,
        }
    ))]
    pub fn take(&mut self) -> Option<T> {
        let Some(job) = self.pending.pop_front() else {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert forall |r:T| !#[trigger] old(self)@.contains(r) by {
                    assert(!old(self).pending@.contains(r));
                }
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(old(self).pending@.contains(job));
            assert(self.pending@ =~= old(self).pending@.subrange(1,old(self).pending@.len() as int));
        }
        self.marks.remove(&job);
        Some(job)
    }
}
