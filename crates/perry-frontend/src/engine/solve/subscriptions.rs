use super::{
    InstanceId,
    events::{Fact, KINDS},
};
use crate::engine::types::{ExprIdx, materialize};

/// The readers to run, in the order in which they became pending.
pub(super) type Worklist = indexmap::IndexSet<InstanceId, rustc_hash::FxBuildHasher>;

/// The readers of each fact, which run again once it changes.
#[derive(Default)]
pub(super) struct Subscriptions {
    /// The body in evaluation, and its innermost expression.
    pub(super) active: Option<(InstanceId, Option<ExprIdx>)>,
    rows: [Vec<Dependency>; KINDS],
    pub(super) changed: bool,
}

struct Dependency {
    readers: Vec<InstanceId>,
    recent: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(row => ensures row.readers@ == Seq::<InstanceId>::empty()))]
fn unread() -> Dependency {
    Dependency {
        readers: Vec::new(),
        recent: 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(at => requires ordered(old(readers)@), ensures at < final(readers)@.len(), final(readers)@[at as int] == reader, ordered(final(readers)@), final(readers)@.to_set() =~= old(readers)@.to_set().insert(reader)))]
fn insert_reader(readers: &mut Vec<InstanceId>, reader: InstanceId) -> usize {
    match readers.binary_search(&reader) {
        Ok(at) => at,
        Err(at) => {
            readers.insert(at, reader);
            at
        }
    }
}

impl Subscriptions {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).ready(), ensures old(self).subscribed(*final(self), reader, fact)))]
    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) {
        let (kind, id) = fact.key();
        let row = materialize(&mut self.rows[kind], id, unread);
        if row.recent >= row.readers.len() || row.readers[row.recent] != reader {
            row.recent = insert_reader(&mut row.readers, reader);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).ready(), ensures old(self).announced(*final(self), fact, old(pending)@, final(pending)@)))]
    pub(super) fn announce(&mut self, pending: &mut Worklist, fact: Fact) {
        if cfg!(any(test, debug_assertions)) {
            self.changed = true;
        }
        let (kind, id) = fact.key();
        let Some(row) = self.rows[kind].get_mut(id) else {
            return;
        };
        let mut current = None;
        let readers = row.readers.as_slice();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant pending@ =~= old(pending)@.union(readers@.take(it.index@).to_set()), current == kept(self.active, readers@.take(it.index@).to_set())))]
        for &reader in readers {
            pending.insert(reader);
            if matches!(self.active, Some((active, _)) if active == reader) {
                current = Some(reader);
            }
        }
        row.readers.clear();
        if let Some(reader) = current {
            row.readers.push(reader);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Subscriptions {
    /// Forget the readers that no longer live.
    pub(super) fn retain(&mut self, live: impl Fn(InstanceId) -> bool) {
        for row in self.rows.iter_mut().flatten() {
            row.readers.retain(|&reader| live(reader));
        }
    }

    pub(super) fn count(&self) -> usize {
        self.rows
            .iter()
            .flatten()
            .map(|row| row.readers.len())
            .sum()
    }
}
