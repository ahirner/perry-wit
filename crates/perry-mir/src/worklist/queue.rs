use std::collections::VecDeque;

/// A local change can leave everything visible to downstream consumers unchanged.
pub enum Change<T> {
    Unchanged,
    Local,
    Forward(T),
}

pub trait Transfer<T, I = T> {
    fn accept(&mut self, input: I) -> Change<T>;
}

pub trait Marks<T> {
    const STACK: bool = false;

    fn insert(&mut self, job: T) -> bool;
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
}

impl<T, M: Default> Default for Worklist<T, M> {
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
            marks: M::default(),
        }
    }
}

impl<T: Copy, M: Marks<T>> Worklist<T, M> {
    pub fn submit<I, F: Transfer<T, I>>(&mut self, fact: &mut F, input: I) -> bool {
        match fact.accept(input) {
            Change::Unchanged => return false,
            Change::Local => {}
            Change::Forward(job) => self.insert(job),
        }
        true
    }

    pub fn insert(&mut self, job: T) {
        if M::STACK {
            self.pending.push_front(job);
        } else if self.marks.insert(job) {
            self.pending.push_back(job);
        }
    }

    /// Release the job before the consumer runs, so it can schedule a stronger request.
    pub fn pop(&mut self) -> Option<T> {
        let job = self.pending.pop_front()?;
        self.marks.remove(job);
        Some(job)
    }
}
