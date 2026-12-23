use std::{
    collections::{HashSet, VecDeque},
    hash::{BuildHasher, Hash},
};

/// A local change can leave everything visible to downstream consumers unchanged.
pub enum Change<T> {
    Unchanged,
    Local,
    Forward(T),
}

pub trait Transfer<T, I = T> {
    fn accept(&mut self, input: I) -> Change<T>;
}

/// Only the FIFO queue maintains a pending membership index.
pub struct Worklist<T, S = std::hash::RandomState, const MARKS: usize = 0> {
    pending: VecDeque<T>,
    marks: [HashSet<T, S>; MARKS],
}

macro_rules! empty_worklist {
    ($size:literal, $marks:expr) => {
        impl<T: Copy + Eq + Hash, S: BuildHasher + Default> Default for Worklist<T, S, $size> {
            fn default() -> Self {
                Self {
                    pending: VecDeque::new(),
                    marks: $marks,
                }
            }
        }
    };
}

empty_worklist!(0, []);
empty_worklist!(1, [HashSet::default()]);

impl<T: Copy + Eq + Hash, S: BuildHasher + Default, const MARKS: usize> Worklist<T, S, MARKS> {
    pub fn submit<I, F: Transfer<T, I>>(&mut self, fact: &mut F, input: I) -> Change<T> {
        let change = fact.accept(input);
        if let Change::Forward(job) = change {
            self.insert(job);
        }
        change
    }

    pub fn insert(&mut self, job: T) -> bool {
        if MARKS == 0 {
            self.pending.push_front(job);
        } else if self.marks[0].insert(job) {
            self.pending.push_back(job);
        } else {
            return false;
        }
        true
    }

    /// Release the job before the consumer runs, so it can schedule a stronger request.
    pub fn pop(&mut self) -> Option<T> {
        let job = self.pending.pop_front()?;
        if MARKS > 0 {
            self.marks[0].remove(&job);
        }
        Some(job)
    }
}

pub type Ordered<T, S = std::hash::RandomState> = Worklist<T, S, 1>;
impl<T: Copy, S> Ordered<T, S> {
    pub fn pending(&self) -> usize {
        self.pending.len()
    }
    pub fn at(&self, pos: usize) -> T {
        self.pending[pos]
    }
}
