//! Interned types and their stable identifiers.
use indexmap::IndexSet;
use std::borrow::Borrow;
use std::hash::Hash;
use std::marker::PhantomData;

mod keys;
use keys::sealed::MintIdx;
pub(crate) use keys::*;

pub(super) struct Interned<I, T> {
    entries: IndexSet<T>,
    marker: PhantomData<fn(I) -> I>,
}

impl<I, T> Default for Interned<I, T> {
    fn default() -> Self {
        Self {
            entries: IndexSet::new(),
            marker: PhantomData,
        }
    }
}

impl<I: Idx, T> std::ops::Index<I> for Interned<I, T> {
    type Output = T;

    fn index(&self, id: I) -> &T {
        &self.entries[id.index()]
    }
}

impl<I: MintIdx, T: Eq + Hash> Interned<I, T> {
    pub(super) fn insert(&mut self, value: T) -> I {
        I::from_usize(self.entries.insert_full(value).0)
    }
    pub(super) fn id<Q: ?Sized + Eq + Hash>(&self, key: &Q) -> Option<I>
    where
        T: Borrow<Q>,
    {
        self.entries.get_index_of(key).map(I::from_usize)
    }
    pub(super) fn intern<'a, Q: ?Sized + Eq + Hash>(&mut self, key: &'a Q) -> I
    where
        T: Borrow<Q> + From<&'a Q>,
    {
        self.id(key).unwrap_or_else(|| self.insert(key.into()))
    }
}

impl super::TypeTable {
    pub(crate) fn named_functions(&self) -> impl Iterator<Item = (TemplateId, Ty)> + '_ {
        self.entries
            .entries
            .iter()
            .enumerate()
            .filter_map(|(i, k)| match *k {
                TyKind::Func(FuncIdentity::Static(f)) => Some((f, Ty::from_usize(i))),
                _ => None,
            })
    }
}

impl TemplateId {
    pub(crate) const INIT: Self = Self(0);
}

mod form;
mod kind;
mod observe;
pub(crate) use form::{ScalarEquality, scalar_equality};
pub(crate) use kind::{Aggregate, FuncIdentity, INITIAL_KINDS, ObjectProp, TyKind};

impl Ty {
    pub(crate) fn integer_value(domain: perry_contract::types::Integer) -> Self {
        if domain.bits() == 64 {
            Self::BIGINT
        } else {
            Self::NUMBER
        }
    }
}
