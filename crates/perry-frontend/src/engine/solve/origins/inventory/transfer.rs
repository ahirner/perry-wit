use super::{Inventory, InventoryId, OriginId, Part, Property};
use crate::engine::solve::{
    events::Fact,
    subscriptions::{Cache, Notify, Readers, Subscriptions},
};
use crate::engine::types::Idx;
use perry_mir::worklist::{Change, Position, Reads, Transfer, Worklist};
use std::collections::HashSet;

pub(super) type Address = (OriginId, Inventory);
pub(super) type Key = (Part, Property);
pub(super) type Contribution = (InventoryId, Key);
pub(super) type Job = (InventoryId, Input);

#[cfg(not(verus_keep_ghost))]
use {core::marker::Sized as KeyView, proof as proof_decl};

pub(super) trait Keys: KeyView {
    type Hasher: std::hash::BuildHasher + Default;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.index() == initial(seq![])))]
    fn empty() -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures copied(old(self), final(self), out)))]
    fn snapshot(&mut self) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures offered(old(self), final(self), key, out)))]
    fn offer(&mut self, key: Key) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns entry(self.index(), index)))]
    fn entry(&self, index: Position) -> Option<Key>;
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).well_formed(),
        ensures old(self).accepted(*final(self), key, out),
    ))]
    pub(super) fn insert(&mut self, key: Key) -> Change<Key> {
        proof! { extend_summary(old(self).precise(), key); }
        let local = match &mut self.local {
            Some(keys) => keys,
            None => self.local.insert(Box::new(S::empty())),
        };
        let exported = (key.0, key.1.unresolved());
        if key != exported && self.image.is_none() {
            self.image = Some(Box::new(local.snapshot()));
        }
        if !local.offer(key) {
            return Change::Unchanged;
        }
        let fresh = match &mut self.image {
            Some(keys) => keys.offer(exported),
            None => true,
        };
        if fresh {
            Change::Forward(exported)
        } else {
            Change::Local
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.exports(out)))]
    pub(super) fn visible_keys(&self) -> Option<&S> {
        match (&self.image, &self.local) {
            (Some(keys), _) | (_, Some(keys)) => Some(keys),
            _ => None,
        }
    }
}

pub(super) struct Row<S: Keys> {
    pub(super) kind: Inventory,
    pub(super) keys: Descriptors<S>,
    pub(super) consumers: HashSet<InventoryId, S::Hasher>,
}

impl<S: Keys> Transfer<Job> for Row<S> {
    fn accept(&mut self, (source, input): Job) -> Change<Job> {
        match input {
            Input::Descriptor(key) => match self.keys.insert(key) {
                Change::Unchanged => Change::Unchanged,
                Change::Local => Change::Local,
                Change::Forward(key) => Change::Forward((source, Input::Descriptor(key))),
            },
            Input::Inspection(target) => {
                if self.consumers.insert(target) {
                    Change::Forward((source, input))
                } else {
                    Change::Unchanged
                }
            }
        }
    }
}

impl<S: Keys> Row<S> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires self.valid(), self.view().visible.contains(key), sound(self.view(), old(out)@),
        ensures sent(self.view(), old(out)@, final(out)@, key, self.consumers@, self.consumers@.len() as int),
    ))]
    fn broadcast(&self, key: Key, out: &mut Vec<Contribution>) {
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant sent(self.view(), old(out)@, out@, key, it.seq().unref().take(it.index@).to_set(), it.index@),
        ))]
        for &consumer in self.consumers.iter() {
            proof! { sending(self.view(), old(out)@, out@, key, it.seq().unref(), it.index@); }
            out.push((consumer, key));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires self.valid(), input.valid(self.view()), old(out)@ == seq![],
        ensures self.emitted(input, final(out)@, *old(reads), *final(reads)),
    ))]
    fn contributions(&self, input: Input, out: &mut Vec<Contribution>, reads: &mut Reads) {
        let target = match input {
            Input::Descriptor(key) => return self.broadcast(key, out),
            Input::Inspection(target) => target,
        };
        let Some(keys) = self.keys.visible_keys() else {
            return;
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant inspected(self.view(), keys.index().items, target, i as int, out@),
                work() ==> reads.traversed(old(reads).positions(), i as nat),
            decreases keys.index().items.len() - i,
        ))]
        while let Some(key) = keys.entry(reads.at(i)) {
            proof! { inspect_key(keys.index().items, self.view(), i as int, target, out@); }
            out.push((target, key));
            i += 1;
        }
    }
}

pub(super) struct Drain<'a, S: Keys, L, C, B> {
    pub(super) rows: &'a mut [Row<S>],
    pub(super) jobs: &'a mut Worklist<Job>,
    pub(super) readers: &'a mut Subscriptions<L, C>,
    pub(super) reads: Reads,
    pub(super) ready: &'a mut B,
    #[cfg(test)]
    pub(super) contributions: &'a mut usize,
}

impl<S: Keys, L: Readers, C: Cache, B: Notify> Drain<'_, S, L, C, B> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), old(self).graph().accepts(source, input),
        ensures old(self).admission(final(self), source, input),
    ))]
    fn offer(&mut self, source: InventoryId, input: Input) {
        #[cfg(test)]
        super::ADMISSIONS.set(super::ADMISSIONS.get() + 1);
        let changed = self
            .jobs
            .submit(&mut self.rows[source.index()], (source, input));
        if changed && matches!(input, Input::Descriptor(_)) {
            self.readers.mark(self.ready, Fact::Inventory(source));
        }
        proof! { advance(old(self).graph(), self.graph(), source, input); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).entry(first, old(batch)@),
        ensures old(self).completed(first, final(self)),
            space() ==> final(batch)@.len() == 0,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    pub(super) fn propagate(&mut self, batch: &mut Vec<Contribution>, first: Job) {
        proof_decl! { let ghost p = Extension { base: self.graph(), root: first }; }
        self.offer(first.0, first.1);
        proof! { begin(p, self.graph()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.ready(), p.progress(self.graph(), batch@), batch@ == seq![],
                p == (Extension { base: old(self).graph(), root: first }),
            decreases self.graph().remaining(),
        ))]
        loop {
            proof_decl! { let ghost was = self.graph(); }
            let Some((origin, delta)) = self.jobs.pop() else {
                proof! { finish(p, was, self.graph()); }
                return;
            };
            self.rows[origin.index()].contributions(delta, batch, &mut self.reads);
            #[cfg(test)]
            {
                *self.contributions += batch.len();
            }
            proof! { service(p, was, self.graph(), (origin, delta), batch@); }
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant self.ready(), self.graph().broadcasts_only(),
                    self.graph().remaining() < was.remaining(), p.progress(self.graph(), batch@.skip(it.index@)),
            ))]
            for &(target, key) in batch.as_slice() {
                self.offer(target, Input::Descriptor(key));
            }
            batch.clear();
        }
    }
}
