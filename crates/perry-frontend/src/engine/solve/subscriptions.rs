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

#[derive(Default)]
struct Dependency {
    readers: Vec<InstanceId>,
    recent: usize,
}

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
    /// Forget the readers that no longer live.
    pub(super) fn retain(&mut self, live: impl Fn(InstanceId) -> bool) {
        for row in self.rows.iter_mut().flatten() {
            row.readers.retain(|&reader| live(reader));
        }
    }

    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) {
        let (kind, id) = fact.key();
        let row = materialize(&mut self.rows[kind], id, Dependency::default);
        if row.readers.get(row.recent) != Some(&reader) {
            row.recent = insert_reader(&mut row.readers, reader);
        }
    }

    pub(super) fn announce(&mut self, pending: &mut Worklist, fact: Fact) {
        if cfg!(any(test, debug_assertions)) {
            self.changed = true;
        }
        let (kind, id) = fact.key();
        let Some(row) = self.rows[kind].get_mut(id) else {
            return;
        };
        for &reader in &row.readers {
            pending.insert(reader);
        }
        let active = self.active.map(|(reader, _)| reader);
        row.readers.retain(|&reader| Some(reader) == active);
    }

    pub(super) fn count(&self) -> usize {
        self.rows
            .iter()
            .flatten()
            .map(|row| row.readers.len())
            .sum()
    }
}
