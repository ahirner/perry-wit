use pliron::utils::table::HSet;
use std::collections::VecDeque;
use std::hash::Hash;

pub struct Worklist<T> {
    pending: VecDeque<T>,
    marks: HSet<T>,
}

impl<T: Eq + Hash + Copy> Default for Worklist<T> {
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: HSet::default(),
        }
    }
}

impl<T: Eq + Hash + Copy> Worklist<T> {
    pub fn insert(&mut self, job: T) {
        if self.marks.insert(job) {
            self.pending.push_back(job);
        }
    }

    pub fn take(&mut self) -> Option<T> {
        let Some(job) = self.pending.pop_front() else {
            return None;
        };
        self.marks.remove(&job);
        Some(job)
    }
}
