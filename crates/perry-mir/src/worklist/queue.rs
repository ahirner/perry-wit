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
    #[cfg_attr(verus_keep_ghost, verus_spec(change =>
        requires old(self).valid(),
        ensures advanced(old(self), final(self), input, change),
    ))]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy + Eq + Hash, S: BuildHasher + Default> Default for Worklist<T, S, 0> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.empty(), out.ready()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: [],
            #[cfg(verus_keep_ghost)]
            events: verus_exec_expr!(Ghost(Seq::empty())),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy + Eq + Hash, S: BuildHasher + Default> Default for Worklist<T, S, 1> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.empty(), out.ready()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: [HashSet::default()],
            #[cfg(verus_keep_ghost)]
            events: verus_exec_expr!(Ghost(Seq::empty())),
        }
    }
}

impl<T: Copy + Eq + Hash, S: BuildHasher + Default, const MARKS: usize> Worklist<T, S, MARKS> {
    #[cfg_attr(verus_keep_ghost, verus_spec(change =>
        requires old(self).ready(), Self::lawful(), old(fact).valid(),
        ensures old(self).submitted(*final(self), old(fact), final(fact), input, change),
    ))]
    pub fn submit<I, F: Transfer<T, I>>(&mut self, fact: &mut F, input: I) -> Change<T> {
        proof! { self.events@ = self.events@.push(Event::Submit); }
        let change = fact.accept(input);
        if let Change::Forward(job) = change {
            self.insert(job);
        }
        change
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), Self::lawful(),
        ensures old(self).admitted(*final(self), Some(job), false),
    ))]
    pub fn insert(&mut self, job: T) {
        proof! { self.events@ = self.events@.push(Event::Insert(job)); }
        if MARKS == 0 {
            self.pending.push_front(job);
        } else if self.marks[0].insert(job) {
            self.pending.push_back(job);
        }
    }

    /// Release the job before the consumer runs, so it can schedule a stronger request.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).ready(), Self::lawful(), MARKS == 0 ==> old(self).jobs().no_duplicates(),
        ensures old(self).served(*final(self), out),
    ))]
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
