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

fn unread() -> Dependency {
    Dependency {
        readers: Vec::new(),
        recent: 0,
    }
}

impl Subscriptions {
    pub(super) fn current(&self) -> Active {
        self.active
    }

    pub(super) fn enter(&mut self, reader: InstanceId, site: Option<ExprIdx>) -> Paused {
        let previous = Paused(self.active);
        self.active = Some((reader, site));
        previous
    }

    pub(super) fn resume(&mut self, previous: Paused) {
        self.active = previous.0;
    }

    pub(super) fn set_dirty(&mut self, dirty: bool) -> bool {
        let previous = self.changed;
        self.changed = dirty;
        previous
    }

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

    pub(super) fn announce(&mut self, pending: &mut Worklist, fact: Fact) {
        if cfg!(any(test, debug_assertions)) {
            self.changed = true;
        }
        let (kind, id) = fact.key();
        let Some(row) = self.rows[kind].get_mut(id) else {
            return;
        };
        let readers = &row.readers;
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
