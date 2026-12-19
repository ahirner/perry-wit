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
pub trait Model<T, I = ()> {}
#[cfg(not(verus_keep_ghost))]
impl<F, T, I> Model<T, I> for F {}
#[cfg(not(verus_keep_ghost))]
use {Model as Active, Model as Transition};

pub trait Transfer<T, I = T>: Transition<T, I> {
    #[cfg_attr(verus_keep_ghost, verus_spec(change =>
        requires old(self).valid(),
        ensures advanced(old(self), final(self), input, change),
    ))]
    fn accept(&mut self, input: I) -> Change<T>;
}

pub trait Marks<T>: Active<T> {
    const STACK: bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(m =>
        ensures if Self::STACK { m.active().is_none() } else { m.active() == Some(Set::empty()) },
    ))]
    fn empty() -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires Self::lawful(), Self::STACK || old(self).active().is_some(),
        ensures update(old(self), final(self), job, pending, ok),
    ))]
    fn set(&mut self, job: T, pending: bool) -> bool;
}

/// Each change already identifies a distinct job.
impl<T> Marks<T> for () {
    const STACK: bool = true;

    fn empty() {}

    fn set(&mut self, _: T, _: bool) -> bool {
        true
    }
}

impl<T: Eq + Hash, S: BuildHasher + Default> Marks<T> for HashSet<T, S> {
    const STACK: bool = false;

    fn empty() -> Self {
        Self::default()
    }

    fn set(&mut self, job: T, pending: bool) -> bool {
        if pending {
            self.insert(job)
        } else {
            self.remove(&job)
        }
    }
}

pub struct Worklist<T, M = ()> {
    pending: VecDeque<T>,
    marks: M,
    #[cfg(verus_keep_ghost)]
    events: Ghost<Seq<Event<T>>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy, M: Marks<T>> Default for Worklist<T, M> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.empty(), out.ready()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: M::empty(),
            #[cfg(verus_keep_ghost)]
            events: verus_exec_expr!(Ghost(Seq::empty())),
        }
    }
}

impl<T: Copy, M: Marks<T>> Worklist<T, M> {
    #[cfg_attr(verus_keep_ghost, verus_spec(changed =>
        requires old(self).ready(), M::lawful(), old(fact).valid(),
        ensures old(self).submitted(*final(self), old(fact), final(fact), input, changed),
    ))]
    pub fn submit<I, F: Transfer<T, I>>(&mut self, fact: &mut F, input: I) -> bool {
        proof! { self.events@ = self.events@.push(Event::Submit); }
        match fact.accept(input) {
            Change::Unchanged => return false,
            Change::Local => {}
            Change::Forward(job) => self.insert(job),
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), M::lawful(),
        ensures old(self).admitted(*final(self), Some(job), false),
    ))]
    pub fn insert(&mut self, job: T) {
        proof! { self.events@ = self.events@.push(Event::Insert(job)); }
        if M::STACK {
            self.pending.push_front(job);
        } else if self.marks.set(job, true) {
            self.pending.push_back(job);
        }
    }

    /// Release the job before the consumer runs, so it can schedule a stronger request.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).ready(), M::lawful(), M::STACK ==> old(self).jobs().no_duplicates(),
        ensures old(self).served(*final(self), out),
    ))]
    pub fn pop(&mut self) -> Option<T> {
        let job = self.pending.pop_front();
        proof! { self.events@ = self.events@.push(Event::Poll(job)); }
        let job = job?;
        self.marks.set(job, false);
        Some(job)
    }
}
