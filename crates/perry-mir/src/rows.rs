//! Tables whose rows are addressed by the typed id they got when appended.
use std::{
    marker::PhantomData,
    ops::{Index, IndexMut},
};

pub(crate) trait RowId: Copy {
    fn new(position: usize) -> Self;
    fn position(self) -> usize;
}

macro_rules! row_ids {
    ($($name:ident),*) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub(crate) struct $name(usize);

        impl crate::rows::RowId for $name {
            fn new(position: usize) -> Self {
                Self(position)
            }

            fn position(self) -> usize {
                self.0
            }
        }
    )*};
}
pub(crate) use row_ids;

pub(crate) struct Rows<I, T> {
    rows: Vec<T>,
    id: PhantomData<I>,
}

impl<I: RowId, T> Rows<I, T> {
    /// The id the next appended row gets.
    pub(crate) fn next_id(&self) -> I {
        I::new(self.rows.len())
    }

    pub(crate) fn push(&mut self, row: T) -> I {
        let id = self.next_id();
        self.rows.push(row);
        id
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn ids(&self) -> impl DoubleEndedIterator<Item = I> + use<I, T> {
        (0..self.rows.len()).map(I::new)
    }

    pub(crate) fn map<U>(&self, row: impl FnMut(&T) -> U) -> Rows<I, U> {
        self.rows.iter().map(row).collect()
    }

    pub(crate) fn values(&self) -> std::slice::Iter<'_, T> {
        self.rows.iter()
    }

    pub(crate) fn values_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.rows.iter_mut()
    }
}

impl<I, T> Default for Rows<I, T> {
    fn default() -> Self {
        Self::from_iter([])
    }
}

impl<I, T> IntoIterator for Rows<I, T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter()
    }
}

impl<I, T> FromIterator<T> for Rows<I, T> {
    fn from_iter<R: IntoIterator<Item = T>>(rows: R) -> Self {
        Self {
            rows: rows.into_iter().collect(),
            id: PhantomData,
        }
    }
}

impl<I: RowId, T> Index<I> for Rows<I, T> {
    type Output = T;

    fn index(&self, id: I) -> &T {
        &self.rows[id.position()]
    }
}

impl<I: RowId, T> IndexMut<I> for Rows<I, T> {
    fn index_mut(&mut self, id: I) -> &mut T {
        &mut self.rows[id.position()]
    }
}
