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
        ensures final(self)@.len()==if id.ordinal_index()<old(self)@.len() {old(self)@.len()}else{(id.ordinal_index()+1) as nat},
            if id.ordinal_index()<old(self)@.len() {*out==old(self)@[id.ordinal_index() as int]}else{initialize.ensures((),*out)},
            final(self)@[id.ordinal_index() as int]==*final(out),
            forall|i:int| 0<=i<final(self)@.len() && i!=id.ordinal_index() ==>
                if i<old(self)@.len() {#[trigger] final(self)@[i]==old(self)@[i]}else{initialize.ensures((),final(self)@[i])},
    ))]
    pub(in crate::engine) fn slot_with<F: Fn() -> T>(&mut self, id: I, initialize: F) -> &mut T {
        let n = id.index();
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant n==id.ordinal_index()<usize::MAX,initialize.requires(()),old(self)@.len()<=self@.len(),
                self@.len()==old(self)@.len() || self@.len()<=n+1,
                forall|i:int| 0<=i<self@.len() ==> if i<old(self)@.len() {#[trigger] self@[i]==old(self)@[i]}else{initialize.ensures((),self@[i])},
            decreases n+1-self@.len(),
        ))]
        while self.data.len() <= n {
            self.data.push(initialize());
        }
        self.at_mut(id)
    }
}

impl<I: Idx, T> IdxVec<I, T> {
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
