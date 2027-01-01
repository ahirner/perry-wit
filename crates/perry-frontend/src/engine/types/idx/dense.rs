use super::{Idx, LocId, sealed};

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct LocationSpan {
    start: u32,
    end: u32,
}

impl LocationSpan {
    pub(in crate::engine) fn locations(self) -> impl ExactSizeIterator<Item = LocId> {
        (self.start..self.end).map(LocId)
    }
    pub(in crate::engine) fn slot(self, slot: u32) -> Option<LocId> {
        let index = self.start.checked_add(slot)?;
        if index < self.end {
            Some(LocId(index))
        } else {
            None
        }
    }
}

impl<T: Copy> IdxVec<LocId, T> {
    pub(in crate::engine) fn append_locations(&mut self, count: usize, initial: T) -> LocationSpan {
        let start = self.data.len();
        assert!(
            count <= u32::MAX as usize - start,
            "location table overflow"
        );
        let end = start + count;
        self.data.resize(end, initial);
        LocationSpan {
            start: start as u32,
            end: end as u32,
        }
    }
}

/// A table indexed only by the key minted for its storage.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Table<I, C> {
    pub(super) data: C,
    marker: std::marker::PhantomData<I>,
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
    pub(crate) fn map<U>(&self, f: impl FnMut(&T) -> U) -> IdxVec<I, U> {
        IdxVec {
            data: self.data.iter().map(f).collect(),
            marker: std::marker::PhantomData,
        }
    }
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

#[inline]
pub(in crate::engine) fn materialize<T, F: Fn() -> T>(
    rows: &mut Vec<T>,
    n: usize,
    initialize: F,
) -> &mut T {
    while rows.len() <= n {
        rows.push(initialize());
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
