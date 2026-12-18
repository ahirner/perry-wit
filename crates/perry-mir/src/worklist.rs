use std::collections::VecDeque;

pub trait Key: Copy {
    type Index;
    fn index(self) -> Self::Index;
}

pub trait Marks<T: Key> {
    fn enable(&mut self, index: T::Index) -> bool;
    fn disable(&mut self, index: T::Index) -> bool;
    fn marked(&self, index: T::Index) -> bool;
}

/// Coalesce duplicate offers. Waves can cancel entries and reactivate them at
/// the tail. A FIFO consumes one job at a time and never holds cancellations.
pub struct Worklist<T: Key, B, const WAVES: bool> {
    order: VecDeque<T>,
    scheduled: B,
    canceled: usize,
}

impl<T: Key, B: Marks<T> + Default, const W: bool> Default for Worklist<T, B, W> {
    fn default() -> Self {
        Self::new(B::default())
    }
}

impl<T: Key, B: Marks<T>, const W: bool> Worklist<T, B, W> {
    pub fn new(scheduled: B) -> Self {
        Self {
            scheduled,
            order: VecDeque::new(),
            canceled: 0,
        }
    }

    pub fn insert(&mut self, job: T) {
        if self.scheduled.enable(job.index()) {
            self.order.push_back(job);
        }
    }

    pub fn slots(&self) -> usize {
        self.order.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots() == 0
    }

    pub fn contains(&self, job: T) -> bool {
        self.scheduled.marked(job.index())
    }
}

impl<T: Key, B: Marks<T>> Worklist<T, B, false> {
    pub(crate) fn pop(&mut self) -> Option<T> {
        let job = self.order.pop_front()?;
        self.scheduled.disable(job.index());
        Some(job)
    }
}

impl<T: Key, B: Marks<T>> Worklist<T, B, true> {
    // Dequeue from the back so the last scheduling position wins.
    fn pack(&mut self) {
        for _ in 0..self.order.len() {
            if let Some(job) = self.order.pop_back()
                && self.scheduled.disable(job.index())
            {
                self.order.push_front(job);
            }
        }
        self.canceled = 0;
    }

    pub fn cancel(&mut self, job: T) {
        if self.scheduled.disable(job.index()) {
            let entries = self.order.len();
            self.canceled += 1;
            if self.canceled > entries / 2 {
                self.pack();
                for job in &self.order {
                    self.scheduled.enable(job.index());
                }
            }
        }
    }

    pub fn drain(&mut self, wave: &mut VecDeque<T>) {
        wave.clear();
        self.pack();
        std::mem::swap(&mut self.order, wave);
    }
}
