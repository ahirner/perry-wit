use super::{Idx, sealed};
#[cfg(verus_keep_ghost)]
use {super::keys::IdModel, vstd::prelude::*};

/// Index-typed vector whose IDs have private fields and are minted only by [`IdxVec::push`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I, T> IdxVec<I, T> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==seq![]))]
    pub(crate) fn new() -> Self {
        Self {
            data: Vec::new(),
            _marker: std::marker::PhantomData,
        }
    }
}

#[allow(private_bounds)]
impl<I: Idx + sealed::MintIdx, T> IdxVec<I, T> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self@.len()<=u32::MAX,ensures out.ordinal_index()==self@.len(),
    ))]
    pub(crate) fn next_id(&self) -> I {
        I::from_usize(self.data.len())
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self)@.len()<=u32::MAX,
        ensures out.ordinal_index()==old(self)@.len(),final(self)@==old(self)@.push(value),
    ))]
    pub(crate) fn push(&mut self, value: T) -> I {
        let id = self.next_id();
        self.data.push(value);
        id
    }
    pub(in crate::engine) fn unwind(&mut self, start: I) -> impl Iterator<Item = T> {
        self.data.drain(start.index()..).rev()
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self@.len()))]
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==if id.ordinal_index()<self@.len(){Some(&self@[id.ordinal_index() as int])}else{None},
    ))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires id.ordinal_index()<usize::MAX,initialize.requires(()),
        ensures crate::coverage::materialized(old(self)@,final(self)@,id.ordinal_index(),initialize,*out,*final(out)),
    ))]
    pub(in crate::engine) fn slot_with<F: Fn() -> T>(&mut self, id: I, initialize: F) -> &mut T {
        materialize(&mut self.data, id.index(), initialize)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires id.ordinal_index()<self@.len(),ensures *out==self@[id.ordinal_index() as int],
    ))]
    pub(crate) fn at(&self, id: I) -> &T {
        &self.data[id.index()]
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires id.ordinal_index()<old(self)@.len(),ensures *out==old(self)@[id.ordinal_index() as int],
            final(self)@==old(self)@.update(id.ordinal_index() as int,*final(out)),
    ))]
    pub(crate) fn at_mut(&mut self, id: I) -> &mut T {
        &mut self.data[id.index()]
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires n<usize::MAX,initialize.requires(()),
    ensures crate::coverage::materialized(old(rows)@,final(rows)@,n,initialize,*out,*final(out)),
))]
pub(in crate::engine) fn materialize<T, F: Fn() -> T>(
    rows: &mut Vec<T>,
    n: usize,
    initialize: F,
) -> &mut T {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant n<usize::MAX,initialize.requires(()),old(rows)@.len()<=rows@.len(),
            rows@.len()==old(rows)@.len() || rows@.len()<=n+1,
            forall|i:int| 0<=i<rows@.len() ==> if i<old(rows)@.len() {#[trigger] rows@[i]==old(rows)@[i]}else{initialize.ensures((),rows@[i])},
        decreases n+1-rows@.len(),
    ))]
    while rows.len() <= n {
        rows.push(initialize());
    }
    &mut rows[n]
}

#[cfg(verus_keep_ghost)]
verus! {
impl<I,T> View for IdxVec<I,T> {
    type V=Seq<T>;
    closed spec fn view(&self)->Seq<T> { self.data@ }
}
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
