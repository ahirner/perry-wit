use crate::worklist::Reads;
use std::rc::Rc;

pub(crate) struct Rows<V, R = ()>(Rc<[Box<[V]>]>, R);

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.rows() == (*items)@))]
pub(crate) fn rows<V>(items: Rc<[Box<[V]>]>) -> Rows<V> {
    Rows(items, ())
}

impl<V> Rows<V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.start(*self)))]
    pub(crate) fn begin(&self) -> Rows<V, Reads> {
        Rows(Rc::clone(&self.0), Reads::EMPTY)
    }
}

impl<V> Rows<V, Reads> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures old(self).opened(*final(self), position, out),
    ))]
    pub(super) fn select(&mut self, position: usize) -> Option<impl ExactSizeIterator<Item = &V>> {
        let Self(rows, reads) = self;
        let row = rows.get(reads.at(position).index())?;
        Some(row.iter())
    }
}
