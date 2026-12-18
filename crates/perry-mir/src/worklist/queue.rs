use std::collections::VecDeque;

/// A local change can leave everything visible to downstream consumers unchanged.
pub enum Change<T> {
    Unchanged,
    Local,
    Forward(T),
}

#[cfg(not(verus_keep_ghost))]
pub trait Transition<T, I> {}
#[cfg(not(verus_keep_ghost))]
impl<F, T, I> Transition<T, I> for F {}

pub trait Transfer<T, I = T>: Transition<T, I> {
    #[cfg_attr(verus_keep_ghost, verus_spec(change =>
        requires old(self).valid(),
        ensures advanced(old(self), final(self), input, change),
    ))]
    fn accept(&mut self, input: I) -> Change<T>;
}

#[cfg(not(verus_keep_ghost))]
pub trait Active<T> {}
#[cfg(not(verus_keep_ghost))]
impl<M, T> Active<T> for M {}

pub trait Marks<T>: Active<T> {
    const STACK: bool = false;

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures update(old(self), final(self), job, true, ok)))]
    fn insert(&mut self, job: T) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures update(old(self), final(self), job, false, ok)))]
    fn remove(&mut self, job: T) -> bool;
}

/// Each change already identifies a distinct job.
impl<T> Marks<T> for () {
    const STACK: bool = true;

    fn insert(&mut self, _: T) -> bool {
        true
    }

    fn remove(&mut self, _: T) -> bool {
        true
    }
}

pub struct Worklist<T, M = ()> {
    pub(super) pending: VecDeque<T>,
    pub(super) marks: M,
    #[cfg(verus_keep_ghost)]
    events: Ghost<Seq<Event<T>>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, M: Default> Default for Worklist<T, M> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.empty()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: M::default(),
            #[cfg(verus_keep_ghost)]
            events: verus_exec_expr!(Ghost(Seq::empty())),
        }
    }
}

impl<T: Copy, M: Marks<T>> Worklist<T, M> {
    #[cfg_attr(verus_keep_ghost, verus_spec(changed =>
        requires old(self).ready(), old(fact).valid(),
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
        requires old(self).ready(),
        ensures old(self).admitted(*final(self), Some(job), false),
    ))]
    pub fn insert(&mut self, job: T) {
        proof! { self.events@ = self.events@.push(Event::Insert(job)); }
        if M::STACK {
            self.pending.push_front(job);
        } else if self.marks.insert(job) {
            self.pending.push_back(job);
        }
    }

    /// Release the job before the consumer runs, so it can schedule a stronger request.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).ready(), M::STACK ==> old(self).jobs().no_duplicates(),
        ensures old(self).served(*final(self), out),
    ))]
    pub fn pop(&mut self) -> Option<T> {
        let job = self.pending.pop_front();
        proof! { self.events@ = self.events@.push(Event::Poll(job)); }
        let job = job?;
        self.marks.remove(job);
        Some(job)
    }
}
