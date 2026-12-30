use super::{
    InstanceId,
    events::{Fact, KINDS},
};
use crate::engine::types::{ExprIdx, materialize};

pub(super) type Worklist = indexmap::IndexSet<InstanceId, rustc_hash::FxBuildHasher>;

#[derive(Default)]
pub(super) struct Subscriptions {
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

impl Subscriptions {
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
