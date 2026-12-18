use std::collections::VecDeque;

mod queue;
mod read;

pub use queue::*;
pub use read::{Position, Reads};

impl<T, M> Worklist<T, M> {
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
        let Worklist { pending, marks, .. } = &mut self.queue;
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
