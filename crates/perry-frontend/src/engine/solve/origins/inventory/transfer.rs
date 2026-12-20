use super::{InventoryId, Part, Property};
use crate::engine::solve::{
    events::Fact,
    subscriptions::{Notify, Readers, Subscriptions},
};
use crate::engine::types::Idx;
use perry_mir::worklist::{Change, Position, Reads, Transfer, Worklist};
use std::collections::HashSet;

pub(super) type Key = (Part, Property);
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

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Input {
    Descriptor(Key),
    Inspection(InventoryId),
}

/// A row allocates its keys on the first write and a separate export index
/// only when a property loses precision at a call boundary.
pub(super) struct Descriptors<S> {
    pub(super) local: S,
    pub(super) image: Option<Box<S>>,
}

#[derive(Default)]
pub(super) struct Row<S: Keys> {
    pub(super) keys: Option<Box<Descriptors<S>>>,
    pub(super) consumers: HashSet<InventoryId, S::Hasher>,
}

impl<S: Keys> Row<S> {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.visible_keys()))]
    fn visible_keys(&self) -> Option<&S> {
        match &self.keys {
            Some(row) => match &row.image {
                Some(image) => Some(image),
                None => Some(&row.local),
            },
            None => None,
        }
    }
}

impl<S: Keys> Transfer<Job> for Row<S> {
    fn accept(&mut self, (source, input): Job) -> Change<Job> {
        let key = match input {
            Input::Descriptor(key) => key,
            Input::Inspection(target) => {
                return if self.consumers.insert(target) {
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
                local: S::empty(),
                image: None,
            })),
        };
        let exported = (key.0, key.1.unresolved());
        if key != exported && row.image.is_none() {
            row.image = Some(Box::new(row.local.snapshot()));
        }
        if !row.local.offer(key) {
            return Change::Unchanged;
        }
        let visible = match &mut row.image {
            Some(image) => image.offer(exported),
            None => true,
        };
        if visible {
            Change::Forward((source, Input::Descriptor(exported)))
        } else {
            Change::Local
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(H))]
pub(super) struct Drain<'a, S: Keys, L, V, H, B> {
    pub(super) rows: &'a mut [Row<S>],
    pub(super) jobs: &'a mut Worklist<Job>,
    pub(super) readers: &'a mut Subscriptions<L, V, H>,
    pub(super) reads: Reads,
    pub(super) ready: &'a mut B,
    #[cfg(test)]
    pub(super) contributions: &'a mut usize,
}

impl<S: Keys, L: Readers, V, H, B: Notify> Drain<'_, S, L, V, H, B> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), old(self).graph().accepts(source, input),
        ensures old(self).admission(final(self), source, input),
    ))]
    fn offer(&mut self, source: InventoryId, input: Input) {
        #[cfg(test)]
        {
            *self.contributions += 1;
        }
        let change = self
            .jobs
            .submit(&mut self.rows[source.index()], (source, input));
        if !matches!(change, Change::Unchanged) && matches!(input, Input::Descriptor(_)) {
            self.readers
                .announce(self.ready, Fact::Inventory(source), None);
        }
        proof! { advance(old(self).graph(), self.graph(), source, input); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).entry(first, old(consumers)@),
        ensures old(self).completed(first, final(self)),
            space() ==> final(consumers)@.len() == 0,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn propagate(&mut self, consumers: &mut Vec<InventoryId>, first: Job) {
        proof_decl! { let ghost p = self.extension(first); }
        self.offer(first.0, first.1);
        proof! { begin(p, self.graph()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.ready(), p.progress(self.graph(), seq![]), self.scanned(p), consumers@ == seq![],
                p == old(self).extension(first),
            decreases self.graph().remaining(),
        ))]
        loop {
            proof_decl! { let ghost was = self.graph(); }
            let Some((origin, delta)) = self.jobs.pop() else {
                proof! { finish(p, was, self.graph()); }
                return;
            };
            match delta {
                Input::Descriptor(key) => {
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant consumers@ =~= it.seq().unref().take(it.index@),
                    ))]
                    for &target in self.rows[origin.index()].consumers.iter() {
                        consumers.push(target);
                    }
                    proof! { service(p, was, self.graph(), (origin, delta), consumers@); }
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant self.ready(), self.graph().broadcasts_only(), self.scanned(p),
                            self.graph().remaining() < was.remaining(),
                            p.progress(self.graph(), Input::Descriptor(key).batch(was.row(origin), consumers@).skip(it.index@)),
                    ))]
                    for &target in consumers.as_slice() {
                        self.offer(target, Input::Descriptor(key));
                    }
                    consumers.clear();
                }
                Input::Inspection(target) => {
                    proof! { service(p, was, self.graph(), (origin, delta), seq![]); }
                    let mut i = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant_except_break self.inspection(p, was, origin, target, i as int, false),
                        ensures self.inspection(p, was, origin, target, i as int, true),
                        decreases usize::MAX - i,
                    ))]
                    while let Some(keys) = self.rows[origin.index()].visible_keys() {
                        let Some(key) = keys.entry(self.reads.at(i)) else {
                            break;
                        };
                        proof! { next(p, was, origin, target, keys.index().items, i as int); }
                        self.offer(target, Input::Descriptor(key));
                        i += 1;
                    }
                    proof! { self.inspected(p, was, origin, target, i as int); }
                }
            }
        }
    }
}
