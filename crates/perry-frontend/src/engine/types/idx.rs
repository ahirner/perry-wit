//! Index-typed vectors, dense IDs, and canonical type keys.
use crate::shapes;
use indexmap::IndexSet;
use perry_hir::types::LocalId;

mod keys;
mod words;
pub(in crate::engine) use words::{LEAF_WORDS, OriginNode, OriginWord};
mod origin_sets;
pub(in crate::engine) use origin_sets::OriginSets;
mod dense;
pub(crate) use dense::IdxVec;
pub(in crate::engine) use dense::materialize;
use keys::sealed;
pub(crate) use keys::*;

/// Nested calls can bind the same keys to different actuals. Each frame
/// sees only its own bindings and restores the shadowed rows on return.
pub(in crate::engine) struct Scoped<K, I, V> {
    current: IdxVec<K, Option<I>>,
    stack: IdxVec<I, (K, Option<I>, V)>,
}

impl<K, I, V> Default for Scoped<K, I, V> {
    fn default() -> Self {
        Self {
            current: IdxVec::new(),
            stack: IdxVec::new(),
        }
    }
}

impl<K: Idx, I: sealed::MintIdx + Ord, V> Scoped<K, I, V> {
    pub(in crate::engine) fn start(&self) -> I {
        self.stack.next_id()
    }

    pub(in crate::engine) fn find(&self, key: K, start: I) -> Option<I> {
        self.current
            .get(key)
            .copied()
            .flatten()
            .filter(|&id| id >= start)
    }

    pub(in crate::engine) fn insert(&mut self, key: K, value: V) -> I {
        let previous = self.current.slot(key).replace(self.stack.next_id());
        self.stack.push((key, previous, value))
    }

    pub(in crate::engine) fn at(&mut self, row: I) -> &mut V {
        &mut self.stack[row].2
    }

    pub(in crate::engine) fn leave(&mut self, start: I) {
        for (key, previous, _) in self.stack.unwind(start) {
            self.current[key] = previous;
        }
    }
}

/// Accumulate by word. Only occupied words survive in an interned key.
#[derive(Default)]
pub(in crate::engine) struct OriginUnion {
    words: IdxVec<WordId, u32>,
    key: Vec<OriginWord>,
}

impl Extend<OriginWord> for OriginUnion {
    #[inline]
    fn extend<T: IntoIterator<Item = OriginWord>>(&mut self, words: T) {
        for word in words {
            let bits = self.words.slot(word.index);
            if *bits == 0 {
                self.key.push(word);
            }
            *bits |= word.bits;
        }
    }
}

impl OriginUnion {
    pub(in crate::engine) fn start(&mut self) {
        self.key.clear();
    }
    pub(in crate::engine) fn finish(&mut self) -> &[OriginWord] {
        for word in &mut self.key {
            word.bits = std::mem::take(&mut self.words[word.index]);
        }
        self.key.sort_unstable_by_key(|word| word.index.index());
        &self.key
    }
}

pub(crate) type VariantCase = (shapes::TypeName, Option<Ty>);

/// Stable, typed keys for append-only sets. Borrow slices on a hit.
pub(crate) struct Interned<I, T, S = std::hash::RandomState> {
    items: IndexSet<T, S>,
    marker: std::marker::PhantomData<fn(I) -> I>,
}

impl<I, T, S: Default> Default for Interned<I, T, S> {
    fn default() -> Self {
        Self {
            items: IndexSet::default(),
            marker: std::marker::PhantomData,
        }
    }
}

impl<I: Idx, T, S> std::ops::Index<I> for Interned<I, T, S> {
    type Output = T;
    fn index(&self, id: I) -> &T {
        &self.items[id.index()]
    }
}

impl<I: sealed::MintIdx, T: Eq + std::hash::Hash, S: std::hash::BuildHasher> Interned<I, T, S> {
    pub(in crate::engine) fn id<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<I>
    where
        T: std::borrow::Borrow<Q>,
    {
        self.items.get_index_of(key).map(I::from_usize)
    }

    pub(in crate::engine) fn lookup<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<&T>
    where
        T: std::borrow::Borrow<Q>,
    {
        self.items.get(key)
    }

    pub(in crate::engine) fn insert(&mut self, value: T) -> I {
        I::from_usize(self.items.insert_full(value).0)
    }
    pub(in crate::engine) fn len(&self) -> usize {
        self.items.len()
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
    #[cfg(test)]
    pub(crate) fn test_id(n: u32) -> Self {
        Self(n)
    }
}

/// Append-only slice pool whose typed spans have private fields and are minted only by [`Pool`].
pub(crate) struct Pool<S, T> {
    data: Vec<T>,
    _marker: std::marker::PhantomData<fn(S) -> S>,
}

impl<S, T> Default for Pool<S, T> {
    fn default() -> Self {
        Self {
            data: Vec::new(),
            _marker: std::marker::PhantomData,
        }
    }
}

#[allow(private_bounds)]
impl<S: sealed::MintSpan, T> Pool<S, T> {
    pub(in crate::engine) fn clear(&mut self) {
        self.data.clear();
    }

    pub(crate) fn extend(&mut self, items: impl IntoIterator<Item = T>) -> S {
        let start = self.data.len();
        self.data.extend(items);
        S::from_range(start, self.data.len() - start)
    }
}

#[allow(private_bounds)]
impl<S: sealed::MintSpan, T> std::ops::Index<S> for Pool<S, T> {
    type Output = [T];
    fn index(&self, span: S) -> &[T] {
        &self.data[span.range()]
    }
}

macro_rules! span_type {
    ($($name:ident),* $(,)?) => {
        $(
            #[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub(crate) struct $name {
                start: u32,
                len: u32,
            }
            impl sealed::MintSpan for $name {
                fn from_range(start: usize, len: usize) -> Self {
                    debug_assert!(u32::try_from(start).is_ok() && u32::try_from(len).is_ok(), "pool span overflow");
                    Self {
                        start: start as u32,
                        len: len as u32,
                    }
                }
                fn range(self) -> std::ops::Range<usize> {
                    let s = self.start as usize;
                    s..s + self.len as usize
                }
            }
        )*
    };
}

span_type!(
    ExportParams,
    BindingSpan,
    PlanSpan,
    ExceptionSpan,
    LocalPlanSpan,
    EnvFieldSpan,
    CaptureConversionSpan,
    CaptureSpan,
    LocationSpan,
    KeySpan,
    PropertySpan,
);

impl<T> IdxVec<LocId, T> {
    pub(in crate::engine) fn append_locations(
        &mut self,
        values: impl ExactSizeIterator<Item = T>,
    ) -> LocationSpan {
        let span = sealed::MintSpan::from_range(self.data.len(), values.len());
        self.data.extend(values);
        span
    }
}

impl LocationSpan {
    pub(in crate::engine) fn locations(self) -> impl ExactSizeIterator<Item = LocId> {
        sealed::MintSpan::range(self).map(sealed::MintIdx::from_usize)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Receiver<T = Ty> {
    Class(ClassInstId),
    Object(T),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum CaptureOwner {
    None,
    Instance(InstanceId),
    Template(TemplateId, Option<Receiver>),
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct FuncIdentity {
    pub(crate) template: TemplateId,
    pub(crate) capture_owner: CaptureOwner,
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
pub(crate) use form::{CellKind, Form, ScalarEquality, initial_forms, scalar_equality};

pub(crate) type TyKind =
    Form<shapes::TypeName, pliron::r#type::TypeHandle, FuncIdentity, crate::source::ClassId>;

impl TyKind {
    pub(crate) fn iterator_view(
        self,
        ctx: &pliron::context::Context,
    ) -> Option<perry_mir::iteration::IteratorView> {
        let (name, _) = self.nominal()?;
        perry_mir::iteration::IteratorView::from_name(name.get(ctx))
    }

    pub(crate) fn nominal(self) -> Option<(shapes::TypeName, Option<TypeListId>)> {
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

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct LocalFlags(u16);

impl LocalFlags {
    pub(crate) const INFERRED: Self = Self(1 << 0);
    pub(crate) const ASSERTED: Self = Self(1 << 1);
    pub(crate) const NON_NULL_ASSERTION: Self = Self(1 << 2);
    pub(crate) const GENERATED: Self = Self(1 << 3);
    pub(crate) const PARAM: Self = Self(1 << 4);
    pub(crate) const PARAM_ANNOTATED: Self = Self(1 << 5);
    pub(crate) const MODULE: Self = Self(1 << 6);
    pub(in crate::engine) const STATIC_FIELD: Self =
        Self((1 << 8) | Self::INFERRED.0 | Self::GENERATED.0 | Self::MODULE.0);
    pub(in crate::engine) const ELEMENT_WRITTEN: Self = Self(1 << 9);
    pub(in crate::engine) const INSPECT: Self = Self(1 << 10);
    pub(in crate::engine) const TYPED_USE: Self = Self(1 << 11);
    pub(in crate::engine) const DYNAMIC_USE: Self = Self(1 << 12);
    pub(in crate::engine) const INSPECT_TYPED: Self = Self(Self::INSPECT.0 | Self::TYPED_USE.0);
    pub(in crate::engine) const SWITCH_PARAMETER: Self = Self(1 << 13);
    pub(crate) fn is_explicit(self) -> bool {
        !self.intersects(Self(Self::GENERATED.0 | Self::INFERRED.0))
    }
    pub(crate) const MODULE_OR_PARAM: Self = Self(Self::MODULE.0 | Self::PARAM.0);
    pub(crate) fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }
    pub(crate) fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
    pub(crate) fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum LocalStorage {
    Module(LocId),
    Activation(u32),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum InitialValue {
    #[default]
    Supplied,
    Undefined,
}

/// HIR rewrites illegal const assignments to throws. Property writes never
/// rebind the root, even when the value is shared with another activation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rebinding {
    Never,
    Owner,
    External,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Capture {
    None,
    AfterDeclaration,
    BeforeDeclaration,
}

/// Shared module bindings use globals. Shared activation bindings use cells.
/// A guarded binding must also distinguish an uninitialized slot from undefined.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Sharing {
    #[default]
    Direct,
    Shared,
    Guarded(NameId),
}

impl Sharing {
    pub(crate) fn guard(self) -> Option<NameId> {
        match self {
            Self::Guarded(name) => Some(name),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct LocalInfo {
    pub(crate) sharing: Sharing,
    pub(crate) rebinding: Rebinding,
    pub(crate) capture: Capture,
    pub(crate) initial: InitialValue,
    pub(crate) role: Option<crate::hir_compat::Binding>,
    pub(crate) element: Option<usize>,
    pub(crate) span: Option<swc_common::Span>,
    pub(crate) id: LocalId,
    pub(crate) owner: TemplateId,
    pub(crate) declared: Ty,
    pub(crate) annotation: Ty,
    pub(crate) storage: LocalStorage,
    pub(crate) flags: LocalFlags,
}

impl LocalInfo {
    pub(in crate::engine) fn share(&mut self) {
        if self.sharing == Sharing::Direct {
            self.sharing = Sharing::Shared;
        }
    }

    pub(crate) fn global(&self) -> bool {
        self.sharing != Sharing::Direct && matches!(self.storage, LocalStorage::Module(_))
    }

    pub(crate) fn cell(&self) -> bool {
        self.sharing != Sharing::Direct && matches!(self.storage, LocalStorage::Activation(_))
    }

    pub(crate) fn cell_guard(&self) -> Option<NameId> {
        self.sharing.guard().filter(|_| self.cell())
    }

    pub(crate) fn reassigned(&self) -> bool {
        self.rebinding != Rebinding::Never
    }

    pub(crate) fn captured(&self) -> bool {
        self.capture != Capture::None
    }

    pub(in crate::engine) fn shared(&self) -> bool {
        self.captured() || self.flags.intersects(LocalFlags::MODULE_OR_PARAM)
    }

    pub(in crate::engine) fn observes_exception(&self) -> bool {
        self.captured()
            || self.flags.contains(LocalFlags::INSPECT)
            || self.flags.contains(LocalFlags::DYNAMIC_USE)
    }

    pub(in crate::engine) fn can_change_during_reentry(&self, reader: TemplateId) -> bool {
        self.rebinding == Rebinding::External || self.owner != reader && self.reassigned()
    }

    pub(in crate::engine) fn implicit_parameter(&self) -> bool {
        self.flags.contains(LocalFlags::PARAM)
            && !self.flags.contains(LocalFlags::PARAM_ANNOTATED)
            && self.declared == Ty::OPEN
    }

    pub(crate) fn declared_dynamic(&self) -> bool {
        self.flags.is_explicit()
            && (!self.flags.contains(LocalFlags::PARAM)
                || self.flags.contains(LocalFlags::PARAM_ANNOTATED))
            && matches!(self.declared, Ty::OPEN | Ty::DYNAMIC)
    }

    pub(crate) fn starts_undefined(&self) -> bool {
        self.initial == InitialValue::Undefined
    }

    pub(crate) fn infers_assignments(&self) -> bool {
        self.starts_undefined() && self.flags.contains(LocalFlags::INFERRED)
    }
}
