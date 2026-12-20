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

#[cfg(not(verus_keep_ghost))]
pub trait Transition<T, I = ()> {}
#[cfg(not(verus_keep_ghost))]
impl<F, T, I> Transition<T, I> for F {}

pub trait Transfer<T, I = T>: Transition<T, I> {
    #[cfg_attr(verus_keep_ghost, verus_spec(change => requires old(self).valid(),
        ensures advanced(old(self), final(self), input, change)))]
    fn accept(&mut self, input: I) -> Change<T>;
}

/// Only the FIFO queue maintains a pending membership index.
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(S))]
pub struct Worklist<T, S = std::hash::RandomState, const MARKS: usize = 0> {
    pending: VecDeque<T>,
    marks: [HashSet<T, S>; MARKS],
    #[cfg(verus_keep_ghost)]
    events: Ghost<Seq<Event<T>>>,
}

macro_rules! empty_worklist {
    ($size:literal, $marks:expr) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl<T: Copy + Eq + Hash, S: BuildHasher + Default> Default for Worklist<T, S, $size> {
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.empty(), out.ready()))]
            fn default() -> Self {
                Self {
                    pending: VecDeque::new(),
                    marks: $marks,
                    #[cfg(verus_keep_ghost)]
                    events: verus_exec_expr!(Ghost(Seq::empty())),
                }
            }
        }
    };
}

empty_worklist!(0, []);
empty_worklist!(1, [HashSet::default()]);

impl<T: Copy + Eq + Hash, S: BuildHasher + Default, const MARKS: usize> Worklist<T, S, MARKS> {
    #[cfg_attr(verus_keep_ghost, verus_spec(change => requires old(self).usable(), old(fact).valid(),
        ensures old(self).submitted(*final(self), old(fact), final(fact), input, change)))]
    pub fn submit<I, F: Transfer<T, I>>(&mut self, fact: &mut F, input: I) -> Change<T> {
        proof! { self.events@ = self.events@.push(Event::Submit); }
        let change = fact.accept(input);
        if let Change::Forward(job) = change {
            self.insert(job);
        }
        change
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(added => requires old(self).usable(),
        ensures old(self).admitted(*final(self), Some(job), false), added == (MARKS == 0 || !old(self).jobs().contains(job))))]
    pub fn insert(&mut self, job: T) -> bool {
        proof! { self.events@ = self.events@.push(Event::Insert(job)); }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).usable(), MARKS == 0 ==> old(self).jobs().no_duplicates(),
        ensures old(self).served(*final(self), out)))]
    pub fn pop(&mut self) -> Option<T> {
        let job = self.pending.pop_front();
        proof! { self.events@ = self.events@.push(Event::Poll(job)); }
        let job = job?;
        if MARKS > 0 {
            self.marks[0].remove(&job);
        }
        Some(job)
    }
}

pub type Ordered<T, S = std::hash::RandomState> = Worklist<T, S, 1>;
impl<T: Copy, S> Ordered<T, S> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.jobs().len()))]
    pub fn pending(&self) -> usize {
        self.pending.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires pos.offset() < self.jobs().len(), returns self.jobs()[pos.offset() as int]))]
    pub fn at(&self, pos: crate::worklist::Position) -> T {
        self.pending[pos.index()]
    }
}
