use crate::worklist::Reads;
use std::rc::Rc;

pub(crate) struct Rows<R>(Rc<[R]>);

pub(crate) struct Pass<R> {
    rows: Rc<[R]>,
    reads: Reads,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.rows() == (*items)@))]
pub(crate) fn rows<R>(items: Rc<[R]>) -> Rows<R> {
    Rows(items)
}

impl<R> Rows<R> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.start(*self)))]
    pub(crate) fn begin(&self) -> Pass<R> {
        Pass {
            rows: Rc::clone(&self.0),
            reads: Reads::EMPTY,
        }
    }
}

impl<R> Pass<R> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).can_open(position, open),
        ensures old(self).opened(*final(self), position, open, out),
    ))]
    pub(super) fn select<'a, I: Iterator>(
        &'a mut self,
        position: usize,
        open: impl FnOnce(&'a R) -> I,
    ) -> Option<impl Iterator<Item = I::Item>> {
        self.rows.get(self.reads.at(position).index()).map(open)
    }
}
