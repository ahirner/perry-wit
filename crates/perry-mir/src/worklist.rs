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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.sound(),out.order().len()==0))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: HSet::default(),
        }
    }
}

impl<T: Eq + Hash + Copy> Worklist<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures final(self).sound(),
        final(self)@==old(self)@.insert(job),
        final(self).order()==if old(self)@.contains(job) {old(self).order()} else {old(self).order().push(job)}))]
    pub fn insert(&mut self, job: T) {
        if self.marks.insert(job) {
            self.pending.push_back(job);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).sound(),
        ensures final(self).sound(), match out {
            Some(x)=>old(self).order() =~= seq![x]+final(self).order(),
            None=>old(self).order().len()==0 && final(self).order().len()==0,
        },
    ))]
    pub fn take(&mut self) -> Option<T> {
        let Some(job) = self.pending.pop_front() else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(old(self).pending@ =~= seq![job]+self.pending@);
        }
        self.marks.remove(&job);
        Some(job)
    }
}
