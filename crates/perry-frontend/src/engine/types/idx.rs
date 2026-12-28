//! Interned types and their stable identifiers.
use crate::TypeName;
use indexmap::IndexMap;

mod bitmap;
mod keys;
pub(crate) use bitmap::Bitmap;
use keys::sealed;
pub(crate) use keys::*;

pub(crate) type VariantCase = (TypeName, Option<Ty>);

/// A table indexed only by the key minted for its storage.
#[derive(Clone, PartialEq, Eq)]
pub(in crate::engine) struct Table<I, C> {
    data: C,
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

/// Stable, typed keys for append-only sets. Borrow slices on a hit.
pub(crate) type Interned<I, K, S = std::hash::RandomState> = Keyed<I, K, (), S>;
pub(in crate::engine) type Keyed<I, K, V, S> = Table<I, IndexMap<K, V, S>>;

impl<I: sealed::MintIdx, T: Eq + std::hash::Hash, V, S: std::hash::BuildHasher> Keyed<I, T, V, S> {
    pub(in crate::engine) fn id<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<I>
    where
        T: std::borrow::Borrow<Q>,
    {
        self.data.get_index_of(key).map(I::from_usize)
    }

    pub(in crate::engine) fn get(&self, key: &T) -> Option<&V> {
        self.data.get(key)
    }
    pub(in crate::engine) fn rows(&self) -> impl Iterator<Item = (I, &T, &V)> {
        self.data
            .iter()
            .enumerate()
            .map(|(i, (k, v))| (I::from_usize(i), k, v))
    }

    pub(in crate::engine) fn row_at(&self, id: I) -> (&T, &V) {
        self.data.get_index(id.index()).unwrap()
    }

    pub(in crate::engine) fn insert_row(&mut self, key: T, value: V) -> I {
        let entry = self.data.entry(key);
        let id = I::from_usize(entry.index());
        entry.or_insert(value);
        id
    }
    pub(in crate::engine) fn len(&self) -> usize {
        self.data.len()
    }
}

impl<I: Idx, T, V, S> std::ops::Index<I> for Keyed<I, T, V, S> {
    type Output = T;
    fn index(&self, id: I) -> &T {
        self.data.get_index(id.index()).unwrap().0
    }
}

impl<I: sealed::MintIdx, T: Eq + std::hash::Hash, S: std::hash::BuildHasher> Interned<I, T, S> {
    pub(in crate::engine) fn insert(&mut self, key: T) -> I {
        self.insert_row(key, ())
    }
    pub(in crate::engine) fn intern<'a, Q: ?Sized + Eq + std::hash::Hash>(
        &mut self,
        value: &'a Q,
    ) -> I
    where
        T: std::borrow::Borrow<Q> + From<&'a Q>,
    {
        match self.id(value) {
            Some(id) => id,
            None => self.insert(value.into()),
        }
    }
}

impl TemplateId {
    pub(crate) const INIT: Self = Self(0);
}

impl CaptureOwner {
    pub(crate) fn is_none(self) -> bool {
        matches!(self, Self::None)
    }
    pub(crate) fn is_some(self) -> bool {
        !self.is_none()
    }
    pub(crate) fn instance(self) -> Option<InstanceId> {
        match self {
            Self::Instance(id) => Some(id),
            _ => None,
        }
    }
}

impl TemplateId {
    pub(crate) fn uncaptured(self) -> FuncIdentity {
        FuncIdentity {
            template: self,
            capture_owner: CaptureOwner::None,
        }
    }
}

mod form;
mod kind;
mod observe;
pub(crate) use form::{ScalarEquality, scalar_equality};
pub(crate) use kind::{
    CaptureOwner, CellKind, FuncIdentity, INITIAL_KINDS, ObjectProp, Receiver, TyKind,
};

impl TyKind {
    pub(crate) fn iterator_view(
        self,
        ctx: &pliron::context::Context,
    ) -> Option<perry_mir::iteration::IteratorView> {
        let (name, _) = self.nominal()?;
        perry_mir::iteration::IteratorView::from_name(name.get(ctx))
    }

    pub(crate) fn nominal(self) -> Option<(TypeName, Option<TypeListId>)> {
        match self {
            Self::Named(id) => Some((id, None)),
            Self::Generic { base, args } => Some((base, Some(args))),
            _ => None,
        }
    }
}

impl Ty {
    pub(crate) fn integer_value(domain: perry_contract::types::Integer) -> Self {
        if domain.bits() == 64 {
            Self::BIGINT
        } else {
            Self::NUMBER
        }
    }
}
