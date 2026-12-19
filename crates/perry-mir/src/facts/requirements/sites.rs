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
        ensures old(self).opened(*final(self), position, out),
    ))]
    pub(super) fn select<'a, T>(&'a mut self, position: usize) -> Option<impl Iterator<Item = T>>
    where
        &'a R: IntoIterator<Item = T>,
    {
        self.rows
            .get(self.reads.at(position).index())
            .map(IntoIterator::into_iter)
    }
}
