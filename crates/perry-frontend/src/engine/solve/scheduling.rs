use super::{BitSet, Idx, Reader, Worklist, subscriptions::Notify};
use perry_mir::worklist::Marks;

impl Reader {
    fn index(self) -> usize {
        match self {
            Self::Body(id) => 2 * id.index(),
            Self::Callback(id) => 2 * id.index() + 1,
        }
    }

    pub(super) fn pending(self, work: &Worklist) -> bool {
        work.marks().contains(self.index())
    }
}

impl Marks<Reader> for BitSet {
    fn insert(&mut self, job: Reader) -> bool {
        self.insert(job.index())
    }

    fn remove(&mut self, job: Reader) -> bool {
        self.remove(job.index())
    }
}

impl Notify for Worklist {
    fn insert(&mut self, reader: Reader) {
        self.insert(reader);
    }
}
