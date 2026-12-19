use crate::worklist::Reads;
use std::rc::Rc;

pub(crate) struct Rows<V>(Rc<[Vec<V>]>);

pub(crate) struct Pass<V> {
    rows: Rc<[Vec<V>]>,
    reads: Reads,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.rows() == (*items)@))]
pub(crate) fn rows<V>(items: Rc<[Vec<V>]>) -> Rows<V> {
    Rows(items)
}

impl<V> Rows<V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.start(*self)))]
    pub(crate) fn begin(&self) -> Pass<V> {
        Pass {
            rows: Rc::clone(&self.0),
            reads: Reads::EMPTY,
        }
    }
}

impl<V> Pass<V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures old(self).opened(*final(self), position, out),
    ))]
    pub(super) fn select(&mut self, position: usize) -> Option<impl Iterator<Item = &V>> {
        let row = self.rows.get(self.reads.at(position).index())?;
        Some(row.iter())
    }
}
