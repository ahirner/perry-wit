use super::{Idx, sealed};

/// Index-typed vector whose IDs have private fields and are minted only by [`IdxVec::push`].
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct IdxVec<I, T> {
    pub(super) data: Vec<T>,
    pub(super) _marker: std::marker::PhantomData<I>,
}

impl<I, T> Default for IdxVec<I, T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<I, T> IdxVec<I, T> {
    pub(crate) fn new() -> Self {
        Self {
            data: Vec::new(),
            _marker: std::marker::PhantomData,
        }
    }
}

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
            _marker: std::marker::PhantomData,
        }
    }
    pub(crate) fn map<U>(&self, f: impl FnMut(&T) -> U) -> IdxVec<I, U> {
        IdxVec {
            data: self.data.iter().map(f).collect(),
            _marker: std::marker::PhantomData,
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
        self.slot_with(id, T::default)
    }

    pub(in crate::engine) fn slot_with<F: Fn() -> T>(&mut self, id: I, initialize: F) -> &mut T {
        materialize(&mut self.data, id.index(), initialize)
    }
    pub(crate) fn at(&self, id: I) -> &T {
        &self.data[id.index()]
    }

    pub(crate) fn at_mut(&mut self, id: I) -> &mut T {
        &mut self.data[id.index()]
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires n < usize::MAX, initialize.requires(()),
    ensures n < final(rows)@.len(), final(rows)@[n as int] == *final(out),
        crate::coverage::growing(old(rows)@, final(rows)@, n, initialize, Some(*out)),
))]
pub(in crate::engine) fn materialize<T, F: Fn() -> T>(
    rows: &mut Vec<T>,
    n: usize,
    initialize: F,
) -> &mut T {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant crate::coverage::growing(old(rows)@, rows@, n, initialize, None),
        decreases n + 1 - rows@.len(),
    ))]
    while rows.len() <= n {
        rows.push(initialize());
    }
    &mut rows[n]
}

impl<I: Idx, T> std::ops::Index<I> for IdxVec<I, T> {
    type Output = T;
    fn index(&self, id: I) -> &T {
        self.at(id)
    }
}

impl<I: Idx, T> std::ops::IndexMut<I> for IdxVec<I, T> {
    fn index_mut(&mut self, id: I) -> &mut T {
        self.at_mut(id)
    }
}
