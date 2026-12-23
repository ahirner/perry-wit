use super::{InventoryId, Part, Property};
use crate::engine::solve::{
    events::Fact,
    subscriptions::{Notify, Subscriptions},
};
use crate::engine::types::Idx;
use perry_mir::worklist::{Change, Ordered, Transfer, Worklist};
use std::collections::HashSet;

pub(super) type Key = (Part, Property);
pub(super) type Job = (InventoryId, Input);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Input {
    Descriptor(Key),
    Inspection(InventoryId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Mark {
    Local(Key),
    Wildcard(Part),
}

#[derive(Default)]
pub(super) struct Descriptors {
    pub(super) local: Vec<Key>,
    image: Option<(usize, Vec<Key>)>,
    members: HashSet<Mark>,
}

#[derive(Default)]
pub(super) struct Row {
    pub(super) keys: Option<Box<Descriptors>>,
    pub(super) consumers: Option<Box<Ordered<InventoryId>>>,
}

impl Row {
    fn contribution(&self, delta: Input, i: usize) -> (InventoryId, Key) {
        match delta {
            Input::Descriptor(key) => (self.consumers.as_ref().unwrap().at(i), key),
            Input::Inspection(target) => {
                let row = self.keys.as_ref().unwrap();
                let key = match &row.image {
                    Some((cut, tail)) if *cut <= i => tail[i - *cut],
                    _ => row.local[i],
                };
                (target, key)
            }
        }
    }
}

impl Transfer<Job> for Row {
    fn accept(&mut self, (source, input): Job) -> Change<Job> {
        let key = match input {
            Input::Descriptor(key) => key,
            Input::Inspection(target) => {
                let targets = self.consumers.get_or_insert_default();
                return if targets.insert(target) {
                    Change::Forward((source, input))
                } else {
                    Change::Unchanged
                };
            }
        };
        let row = self.keys.get_or_insert_default();
        if !row.members.insert(Mark::Local(key)) {
            return Change::Unchanged;
        }
        let exported = (key.0, key.1.unresolved());
        if key != exported && row.image.is_none() {
            row.image = Some((row.local.len(), Vec::new()));
        }
        row.local.push(key);
        if exported.1 == Property::Any && !row.members.insert(Mark::Wildcard(key.0)) {
            return Change::Local;
        }
        if let Some((_, keys)) = &mut row.image {
            keys.push(exported);
        }
        Change::Forward((source, Input::Descriptor(exported)))
    }
}

pub(super) struct Drain<'a, S, V, B> {
    pub(super) rows: &'a mut [Row],
    pub(super) jobs: &'a mut Worklist<Job>,
    pub(super) readers: &'a mut Subscriptions<V, S>,
    pub(super) ready: &'a mut B,
    #[cfg(test)]
    pub(super) contributions: &'a mut usize,
}

impl<S, V, B: Notify> Drain<'_, S, V, B> {
    fn offer(&mut self, job: Job) {
        let (source, input) = job;
        #[cfg(test)]
        {
            *self.contributions += 1;
        }
        let change = self.jobs.submit(&mut self.rows[source.index()], job);
        if !matches!(change, Change::Unchanged) && matches!(input, Input::Descriptor(_)) {
            self.readers
                .announce(self.ready, Fact::Inventory(source), None);
        }
    }

    pub(super) fn propagate(&mut self, first: Job) {
        self.offer(first);
        while let Some((origin, delta)) = self.jobs.pop() {
            let row = &self.rows[origin.index()];
            let n = match delta {
                Input::Descriptor(_) => match &row.consumers {
                    Some(q) => q.pending(),
                    None => 0,
                },
                Input::Inspection(_) => match &row.keys {
                    None => 0,
                    Some(keys) => match &keys.image {
                        Some((cut, tail)) => *cut + tail.len(),
                        None => keys.local.len(),
                    },
                },
            };
            for i in 0..n {
                let (target, key) = self.rows[origin.index()].contribution(delta, i);
                self.offer((target, Input::Descriptor(key)));
            }
        }
    }
}
