use super::{Idx, LocId, sealed};

#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct LocationSpan {
    start: u32,
    end: u32,
}

impl LocationSpan {
    pub(in crate::engine) fn locations(self) -> impl ExactSizeIterator<Item = LocId> {
        (self.start..self.end).map(LocId)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.address(slot)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(span => requires old(self)@.len() + count <= u32::MAX, vstd::pervasive::obeys_clone_eq::<T>(),
        ensures final(self)@ =~= old(self)@ + Seq::new(count as nat, |_| initial), span.fresh(old(self)@.len(), count as nat)))]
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
#[cfg_attr(verus_keep_ghost, verus_verify(reject_recursive_types(I)))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I: Idx + sealed::MintIdx, T> IdxVec<I, T> {
    pub(crate) fn next_id(&self) -> I {
        I::from_usize(self.data.len())
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.push(value)))]
    pub(crate) fn push(&mut self, value: T) -> I {
        let id = self.next_id();
        self.data.push(value);
        id
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self@.len()))]
    pub(crate) fn len(&self) -> usize {
        self.data.len()
    }
    pub(crate) fn ids(&self) -> impl DoubleEndedIterator<Item = I> + use<I, T> {
        (0..self.len()).map(I::from_usize)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@.len() == self@.len(),
        forall |i: int| 0 <= i < self@.len() ==> vstd::pervasive::cloned(value, #[trigger] out@[i])))]
    pub(crate) fn filled<U: Clone>(&self, value: U) -> IdxVec<I, U> {
        IdxVec {
            data: vec![value; self.len()],
            marker: std::marker::PhantomData,
        }
    }
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.data
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self@.len() == 0))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns if id.at() < self@.len() { Some(&self@[id.at() as int]) } else { None }))]
    pub(crate) fn get(&self, id: I) -> Option<&T> {
        self.data.get(id.index())
    }
    /// Materialize a slot for an ID minted by the primary table.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires id.at() < usize::MAX, ensures
        id.at() < final(self)@.len(), *final(out) == final(self)@[id.at() as int],
        extended(old(self)@, final(self)@, T::default, id.at() as int), filled(old(self)@, id.at() as int, *out, T::default)))]
    pub(in crate::engine) fn slot(&mut self, id: I) -> &mut T
    where
        T: Default,
    {
        materialize(&mut self.data, id.index(), T::default)
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires n < usize::MAX, initialize.requires(()), ensures n < final(rows)@.len(), extended(old(rows)@, final(rows)@, initialize, n as int), filled(old(rows)@, n as int, *out, initialize), *final(out) == final(rows)@[n as int]))]
pub(in crate::engine) fn materialize<T, F: Fn() -> T>(
    rows: &mut Vec<T>,
    n: usize,
    initialize: F,
) -> &mut T {
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant extended(old(rows)@, rows@, initialize, -1) decreases n + 1 - rows@.len()))]
    while rows.len() <= n {
        rows.push(initialize());
    }
    &mut rows[n]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I: Idx, T> std::ops::Index<I> for IdxVec<I, T> {
    type Output = T;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns &self@[id.at() as int]))]
    fn index(&self, id: I) -> &Self::Output {
        &self.data[id.index()]
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I: Idx, T> std::ops::IndexMut<I> for IdxVec<I, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures *out == old(self)@[id.at() as int], final(self)@ == old(self)@.update(id.at() as int, *final(out))))]
    fn index_mut(&mut self, id: I) -> &mut T {
        &mut self.data[id.index()]
    }
}
