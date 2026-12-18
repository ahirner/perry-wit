use super::{Inventory, InventoryId, OriginId, Part, Property};
use crate::engine::solve::{
    events::Fact,
    subscriptions::{Cache, Notify, Readers, Subscriptions},
};
use crate::engine::types::Idx;
use perry_mir::worklist::{Change, Transfer, Worklist};
use std::collections::HashSet;

pub(super) type Address = (OriginId, Inventory);
pub(super) type Key = (Part, Property);
pub(super) type Contribution = (InventoryId, Key);
pub(super) type Job = (InventoryId, Input);

pub(super) trait Keys: Default + Clone {
    type Hasher: std::hash::BuildHasher + Default;

    fn offer(&mut self, key: Key) -> bool;
    fn entry(&self, index: usize) -> Option<Key>;
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Input {
    Descriptor(Key),
    Inspection(InventoryId),
}

/// The first argument key separates the ordered exports from the precise local keys.
#[derive(Default)]
pub(super) struct Descriptors<S> {
    pub(super) local: Option<Box<S>>,
    pub(super) image: Option<Box<S>>,
}

impl<S: Keys> Descriptors<S> {
    pub(super) fn insert(&mut self, key: Key) -> Change<Key> {
        let local = self.local.get_or_insert_default();
        let exported = (key.0, key.1.unresolved());
        if key != exported && self.image.is_none() {
            self.image = Some(local.clone());
        }
        if !local.offer(key) {
            return Change::Unchanged;
        }
        if let Some(keys) = &mut self.image
            && !keys.offer(exported)
        {
            return Change::Local;
        }
        Change::Forward(exported)
    }

    pub(super) fn exported(&self) -> Option<&S> {
        self.image.as_deref().or(self.local.as_deref())
    }
}

pub(super) struct Row<S: Keys> {
    pub(super) kind: Inventory,
    pub(super) keys: Descriptors<S>,
    pub(super) consumers: HashSet<InventoryId, S::Hasher>,
}

impl<S: Keys> Transfer<Job> for Row<S> {
    type Input = Job;

    fn accept(&mut self, (source, input): Job) -> Change<Job> {
        match input {
            Input::Descriptor(key) => match self.keys.insert(key) {
                Change::Unchanged => Change::Unchanged,
                Change::Local => Change::Local,
                Change::Forward(key) => Change::Forward((source, Input::Descriptor(key))),
            },
            Input::Inspection(target) if self.consumers.insert(target) => {
                Change::Forward((source, input))
            }
            Input::Inspection(_) => Change::Unchanged,
        }
    }
}

impl<S: Keys> Row<S> {
    fn contributions(&self, input: Input, out: &mut Vec<Contribution>) {
        match input {
            Input::Descriptor(key) => {
                for &consumer in &self.consumers {
                    out.push((consumer, key));
                }
            }
            Input::Inspection(target) => {
                if let Some(keys) = self.keys.exported() {
                    let mut i = 0;
                    while let Some(key) = keys.entry(i) {
                        out.push((target, key));
                        i += 1;
                    }
                }
            }
        }
    }
}

pub(super) struct Drain<'a, S: Keys, L, C, B> {
    pub(super) rows: &'a mut [Row<S>],
    pub(super) jobs: &'a mut Worklist<Job>,
    pub(super) readers: &'a mut Subscriptions<L, C>,
    pub(super) ready: &'a mut B,
    #[cfg(test)]
    pub(super) contributions: &'a mut usize,
}

impl<S: Keys, L: Readers, C: Cache, B: Notify> Drain<'_, S, L, C, B> {
    fn offer(&mut self, source: InventoryId, input: Input) {
        #[cfg(test)]
        super::ADMISSIONS.set(super::ADMISSIONS.get() + 1);
        let changed = self
            .jobs
            .submit(&mut self.rows[source.index()], (source, input));
        if changed && matches!(input, Input::Descriptor(_)) {
            self.readers.mark(self.ready, Fact::Inventory(source));
        }
    }

    pub(super) fn propagate(&mut self, batch: &mut Vec<Contribution>, first: Job) {
        self.offer(first.0, first.1);
        while let Some((origin, delta)) = self.jobs.pop() {
            self.rows[origin.index()].contributions(delta, batch);
            #[cfg(test)]
            {
                *self.contributions += batch.len();
            }
            for &(target, key) in batch.as_slice() {
                self.offer(target, Input::Descriptor(key));
            }
            batch.clear();
        }
    }
}
