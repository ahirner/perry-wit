use super::{
    InstanceId,
    events::{Fact, KINDS},
};
use crate::engine::types::{ExprIdx, materialize};

pub(super) type Worklist = indexmap::IndexSet<InstanceId, rustc_hash::FxBuildHasher>;

type Active = Option<(InstanceId, Option<ExprIdx>)>;

#[must_use]
pub(super) struct Paused(Active);

#[derive(Default)]
pub(super) struct Subscriptions {
    active: Active,
    rows: [Vec<Dependency>; KINDS],
    changed: bool,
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

impl Subscriptions {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.context()))]
    pub(super) fn current(&self) -> Active {
        self.active
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(previous => ensures previous.saved(*old(self)), final(self).context() == Some((reader,site)), final(self).retains(*old(self))))]
    pub(super) fn enter(&mut self, reader: InstanceId, site: Option<ExprIdx>) -> Paused {
        let previous = Paused(self.active);
        self.active = Some((reader, site));
        previous
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures previous.saved(*final(self)), final(self).retains(*old(self))))]
    pub(super) fn resume(&mut self, previous: Paused) {
        self.active = previous.0;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(previous => ensures previous == old(self).dirty(), final(self).dirty() == dirty, final(self).resumes(*old(self)), final(self).retains(*old(self))))]
    pub(super) fn set_dirty(&mut self, dirty: bool) -> bool {
        let previous = self.changed;
        self.changed = dirty;
        previous
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).ready(), ensures old(self).subscribed(*final(self), reader, fact)))]
    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) {
        let (kind, id) = fact.key();
        let row = materialize(&mut self.rows[kind], id, unread);
        if row.recent < row.readers.len() && row.readers[row.recent] == reader {
            return;
        }
        row.recent = match row.readers.binary_search(&reader) {
            Ok(at) => at,
            Err(at) => {
                row.readers.insert(at, reader);
                at
            }
        };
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
        let readers = &row.readers;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant pending@ =~= old(pending)@.union(readers@.take(it.index@).to_set())))]
        for &reader in readers {
            pending.insert(reader);
        }
        match self.active {
            Some((reader, _)) if row.readers.binary_search(&reader).is_ok() => {
                row.readers.clear();
                row.readers.push(reader);
            }
            _ => row.readers.clear(),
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
