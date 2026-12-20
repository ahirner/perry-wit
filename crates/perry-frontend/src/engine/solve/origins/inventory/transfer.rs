use super::{InventoryId, Part, Property};
use crate::engine::solve::{
    events::Fact,
    subscriptions::{Notify, Subscriptions},
};
use crate::engine::types::Idx;
use perry_mir::worklist::{Change, Ordered, Position, Reads, Transfer, Worklist};
use std::collections::HashSet;

pub(super) type Key = (Part, Property);
pub(super) type Job = (InventoryId, Input);

#[cfg(not(verus_keep_ghost))]
use proof as proof_decl;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Input {
    Descriptor(Key),
    Inspection(InventoryId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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

impl Descriptors {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.suffix()))]
    fn suffix(&self) -> &Option<(usize, Vec<Key>)> {
        &self.image
    }
}

impl Row {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires source.0 < rows@.len(), rows@[source.0 as int].view().valid(),
            pos.offset() < delta.batch(source,rows@[source.0 as int].view()).len(),
        returns delta.batch(source,rows@[source.0 as int].view())[pos.offset() as int].1))]
    fn contribution(
        rows: &[Self],
        source: InventoryId,
        delta: Input,
        pos: Position,
    ) -> (InventoryId, Key) {
        let row = &rows[source.index()];
        match delta {
            Input::Descriptor(key) => (row.consumers.as_ref().unwrap().at(pos), key),
            Input::Inspection(target) => {
                let row = row.keys.as_ref().unwrap();
                let i = pos.index();
                let key = match row.suffix() {
                    Some((cut, tail)) if *cut <= i => tail[i - *cut],
                    _ => row.local[i],
                };
                (target, key)
            }
        }
    }
}

impl Transfer<Job> for Row {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn accept(&mut self, (source, input): Job) -> Change<Job> {
        let key = match input {
            Input::Descriptor(key) => key,
            Input::Inspection(target) => {
                let targets = match &mut self.consumers {
                    Some(q) => q,
                    None => self.consumers.insert(Box::new(Ordered::default())),
                };
                return if targets.insert(target) {
                    Change::Forward((source, input))
                } else {
                    Change::Unchanged
                };
            }
        };
        proof! { extend_summary(old(self).view().local, key); }
        let row = match &mut self.keys {
            Some(row) => row,
            None => self.keys.insert(Box::new(Descriptors {
                local: Vec::new(),
                image: None,
                members: HashSet::default(),
            })),
        };
        proof! { assert(row.members@.contains(Mark::Wildcard(key.0)) == old(self).view().visible.contains((key.0,Property::Any))); }
        if !row.members.insert(Mark::Local(key)) {
            return Change::Unchanged;
        }
        let exported = (key.0, key.1.unresolved());
        if key != exported && row.image.is_none() {
            row.image = Some((row.local.len(), Vec::new()));
        }
        row.local.push(key);
        proof! { assert(row.local.len() == row.local@.len()); }
        if exported.1 == Property::Any && !row.members.insert(Mark::Wildcard(key.0)) {
            proof! {assert(self.view().visible =~= old(self).view().visible);}
            return Change::Local;
        }
        if let Some((_, keys)) = &mut row.image {
            keys.push(exported);
        }
        proof! {assert(self.view().visible =~= old(self).view().visible.push(exported));}
        Change::Forward((source, Input::Descriptor(exported)))
    }
}

#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(S))]
pub(super) struct Drain<'a, S, V, B> {
    pub(super) rows: &'a mut [Row],
    pub(super) jobs: &'a mut Worklist<Job>,
    pub(super) readers: &'a mut Subscriptions<V, S>,
    pub(super) reads: Reads,
    pub(super) ready: &'a mut B,
    #[cfg(test)]
    pub(super) contributions: &'a mut usize,
}

impl<S, V, B: Notify> Drain<'_, S, V, B> {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).accepts(job),
        ensures old(self).admission(final(self), job.0, job.1)))]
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
        proof! { advance(old(self).graph(), self.graph(), source, input); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).entry(first),
        ensures old(self).completed(first, final(self))))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn propagate(&mut self, first: Job) {
        self.offer(first);
        proof! { begin(old(self).extension(first), self.graph()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.running(old(self).extension(first), seq![]),
            decreases self.graph().remaining()))]
        loop {
            proof_decl! { let ghost was = self.graph(); }
            let Some((origin, delta)) = self.jobs.pop() else {
                proof! { finish(old(self).extension(first), was, self.graph()); }
                return;
            };
            proof! { service(old(self).extension(first), was, self.graph(), (origin, delta)); }
            let row = &self.rows[origin.index()];
            let n = match delta {
                Input::Descriptor(_) => match &row.consumers {
                    Some(q) => q.pending(),
                    None => 0,
                },
                Input::Inspection(_) => match &row.keys {
                    None => 0,
                    Some(keys) => match keys.suffix() {
                        Some((cut, tail)) => *cut + tail.len(),
                        None => keys.local.len(),
                    },
                },
            };
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant self.sending(old(self).extension(first), was, origin, delta, n, it.index@)))]
            for i in 0..n {
                let (target, key) = Row::contribution(self.rows, origin, delta, self.reads.at(i));
                proof! { let v = was.row(origin).scan;
                assert(i < v.len() ==> v.take(i+1).drop_last() =~= v.take(i as int)); }
                self.offer((target, Input::Descriptor(key)));
            }
        }
    }
}
