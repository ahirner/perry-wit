use super::{Idx, sealed};

/// A table indexed only by the key minted for its storage.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Table<I, C> {
    pub(super) data: C,
    marker: std::marker::PhantomData<fn(I) -> I>,
}

impl<I, C: Default> Default for Table<I, C> {
    fn default() -> Self {
        Self {
            data: C::default(),
            marker: std::marker::PhantomData,
        }
    }
}

pub(crate) type IdxVec<I, T> = Table<I, Vec<T>>;

#[allow(private_bounds)]
impl<I: Idx + sealed::MintIdx, T> IdxVec<I, T> {
    pub(crate) fn next_id(&self) -> I {
        I::from_usize(self.data.len())
    }
    pub(crate) fn push(&mut self, value: T) -> I {
        let id = self.next_id();
        self.data.push(value);
        id
    }
    pub(in crate::engine) fn unwind(&mut self, start: I) -> impl Iterator<Item = T> {
        self.data.drain(start.index()..).rev()
    }
    pub(crate) fn len(&self) -> usize {
        self.data.len()
    }
    pub(crate) fn ids(&self) -> impl DoubleEndedIterator<Item = I> + use<I, T> {
        (0..self.len()).map(I::from_usize)
    }
    pub(crate) fn filled<U: Clone>(&self, value: U) -> IdxVec<I, U> {
        IdxVec {
            data: vec![value; self.len()],
            marker: std::marker::PhantomData,
        }
    }
    pub(crate) fn map<U>(&self, f: impl FnMut(&T) -> U) -> IdxVec<I, U> {
        IdxVec {
            data: self.data.iter().map(f).collect(),
            marker: std::marker::PhantomData,
        }
    }
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.data
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.data.is_empty()
    }
    pub(crate) fn iter(&self) -> std::slice::Iter<'_, T> {
        self.data.iter()
    }
    pub(crate) fn iter_enumerated(&self) -> impl Iterator<Item = (I, &T)> {
        self.data
            .iter()
            .enumerate()
            .map(|(i, v)| (I::from_usize(i), v))
    }
}

impl<I: Idx, T> IdxVec<I, T> {
    pub(crate) fn get(&self, id: I) -> Option<&T> {
        self.data.get(id.index())
    }
    /// Materialize a slot for an ID minted by the primary table.
    pub(in crate::engine) fn slot(&mut self, id: I) -> &mut T
    where
        T: Default,
    {
        materialize(&mut self.data, id.index(), T::default)
    }
}

#[cold]
#[cfg_attr(verus_keep_ghost, verus_spec(requires n < usize::MAX, initialize.requires(()), ensures n < final(rows)@.len(), crate::coverage::growing(old(rows)@, final(rows)@, n, initialize, None)))]
fn grow<T, F: Fn() -> T>(rows: &mut Vec<T>, n: usize, initialize: F) {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant rows@.len() == old(rows)@.len() + it.index@, crate::coverage::growing(old(rows)@, rows@, n, initialize, None)))]
    for _ in rows.len()..=n {
        rows.push(initialize());
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires n < usize::MAX, initialize.requires(()), ensures n < final(rows)@.len(), final(rows)@[n as int] == *final(out), crate::coverage::growing(old(rows)@, final(rows)@, n, initialize, Some(*out))))]
pub(in crate::engine) fn materialize<T, F: Fn() -> T>(
    rows: &mut Vec<T>,
    n: usize,
    initialize: F,
) -> &mut T {
    if n >= rows.len() {
        grow(rows, n, initialize);
    }
    &mut rows[n]
}

impl<I: Idx, T> std::ops::Index<I> for IdxVec<I, T> {
    type Output = T;
    fn index(&self, id: I) -> &Self::Output {
        &self.data[id.index()]
    }
}

impl<I: Idx, T> std::ops::IndexMut<I> for IdxVec<I, T> {
    fn index_mut(&mut self, id: I) -> &mut T {
        &mut self.data[id.index()]
    }
}
