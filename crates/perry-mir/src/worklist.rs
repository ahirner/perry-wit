use std::collections::VecDeque;

/// A local change can leave everything visible to downstream consumers unchanged.
pub enum Change<T> {
    Unchanged,
    Local,
    Forward(T),
}

pub trait Transfer<T> {
    type Input;

    fn accept(&mut self, input: Self::Input) -> Change<T>;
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
    pending: VecDeque<T>,
    marks: M,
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
    pub fn submit<F: Transfer<T>>(&mut self, fact: &mut F, input: F::Input) -> bool {
        match fact.accept(input) {
            Change::Unchanged => return false,
            Change::Local => {}
            Change::Forward(job) => self.insert(job),
        }
        true
    }

    pub fn insert(&mut self, job: T) {
        if self.marks.insert(job) {
            self.pending.push_back(job);
        }
    }

    /// Release the job before the consumer runs, so it can schedule a stronger request.
    pub fn pop(&mut self) -> Option<T> {
        let job = if M::STACK {
            self.pending.pop_back()
        } else {
            self.pending.pop_front()
        }?;
        self.marks.remove(job);
        Some(job)
    }

    pub fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }
}

/// Readers canceled during a wave can become eligible again at the tail.
pub struct Waves<T, M> {
    queue: Worklist<T, M>,
    canceled: usize,
}

impl<T, M: Default> Default for Waves<T, M> {
    fn default() -> Self {
        Self {
            queue: Worklist::default(),
            canceled: 0,
        }
    }
}

impl<T: Copy, M: Marks<T>> Waves<T, M> {
    pub fn insert(&mut self, job: T) {
        self.queue.insert(job);
    }

    pub fn marks(&self) -> &M {
        &self.queue.marks
    }

    pub fn slots(&self) -> usize {
        self.queue.pending.len()
    }

    pub fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }

    fn pack(&mut self) {
        let Worklist { pending, marks } = &mut self.queue;
        for _ in 0..pending.len() {
            if let Some(job) = pending.pop_back()
                && marks.remove(job)
            {
                pending.push_front(job);
            }
        }
        self.canceled = 0;
    }

    pub fn cancel(&mut self, job: T) {
        if self.queue.marks.remove(job) {
            self.canceled += 1;
            if self.canceled > self.slots() / 2 {
                self.pack();
                for &job in &self.queue.pending {
                    self.queue.marks.insert(job);
                }
            }
        }
    }

    pub fn drain(&mut self, wave: &mut VecDeque<T>) {
        wave.clear();
        self.pack();
        std::mem::swap(&mut self.queue.pending, wave);
    }
}
