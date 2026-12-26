//! Index-typed vectors, dense IDs, and canonical type keys.
use crate::{
    engine::builtins::GeneratorKind,
    shapes::{self, TypeName},
    source::CollectionKind,
};
use indexmap::IndexMap;
use perry_hir::types::LocalId;
use perry_mir::{
    BuiltinHome,
    iteration::{IterableRecord, IteratorView},
};
use pliron::context::Context;

mod keys;
mod words;
pub(in crate::engine) use words::{LEAF_WORDS, OriginNode, OriginWord};
mod origin_sets;
pub(in crate::engine) use origin_sets::OriginSets;
mod dense;
pub(crate) use dense::IdxVec;
pub(in crate::engine) use dense::materialize;
mod bitmap;
pub(crate) use bitmap::Bitmap;
use keys::sealed;
pub(crate) use keys::*;

/// Nested calls can bind the same keys to different actuals. Each frame
/// sees only its own bindings and restores the shadowed rows on return.
/// `current` stores `row.raw() + 1` (`0` = unbound) for aligned 4-byte lookup.
pub(in crate::engine) struct Scoped<K, I, V> {
    current: IdxVec<K, u32>,
    stack: IdxVec<I, (K, u32, V)>,
}

impl<K, I, V> Default for Scoped<K, I, V> {
    fn default() -> Self {
        Self {
            current: IdxVec::default(),
            stack: IdxVec::default(),
        }
    }
}

impl<K: Idx, I: sealed::MintIdx + Ord, V> Scoped<K, I, V> {
    #[inline]
    pub(in crate::engine) fn start(&self) -> I {
        self.stack.next_id()
    }

    /// Return the current frame’s row and whether this call created it.
    #[inline]
    pub(in crate::engine) fn bind(
        &mut self,
        key: K,
        start: I,
        value: impl FnOnce() -> V,
    ) -> (I, bool) {
        let slot = self.current.slot(key);
        let cur = *slot;
        if cur > start.raw() {
            return (I::from_usize((cur - 1) as usize), false);
        }
        let next = self.stack.next_id();
        debug_assert!(next.raw() < u32::MAX, "scoped table overflow");
        *slot = next.raw() + 1;
        (self.stack.push((key, cur, value())), true)
    }

    #[inline]
    pub(in crate::engine) fn at(&mut self, row: I) -> &mut V {
        &mut self.stack[row].2
    }

    #[inline]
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

    #[inline]
    pub(in crate::engine) fn extend_slice(&mut self, words: &[OriginWord]) {
        let Some(last) = words.last() else {
            return;
        };
        let need = last.index.index() + 1;
        if need > self.words.len() {
            self.words.data.resize(need, 0);
        }
        for &word in words {
            let bits = &mut self.words[word.index];
            if *bits == 0 {
                self.key.push(word);
            }
            *bits |= word.bits;
        }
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
pub(crate) type Interned<I, K, S = std::hash::RandomState> = Keyed<I, K, (), S>;
pub(in crate::engine) type Keyed<I, K, V, S> = dense::Table<I, IndexMap<K, V, S>>;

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
    #[cfg(test)]
    pub(crate) fn test_id(n: u32) -> Self {
        Self(n)
    }
}

/// Append-only slice pool whose typed spans have private fields and are minted only by [`Pool`].
pub(crate) type Pool<S, T> = dense::Table<S, Vec<T>>;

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

macro_rules! span_type {
    ($($name:ident),* $(,)?) => {
        $(
            #[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub(crate) struct $name {
                start: u32,
                len: u32,
            }
            impl<T> std::ops::Index<$name> for Pool<$name, T> {
                type Output = [T];
                fn index(&self, span: $name) -> &[T] {
                    &self.data[sealed::MintSpan::range(span)]
                }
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
    CaptureSpan,
    LocationSpan,
    KeySpan,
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

/// The class of an object whose slots hold the types of its elements.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Collection {
    Native(BuiltinHome),
    Iterator(IteratorView),
    /// Any object that iterates over elements of one type.
    Iterable,
    /// A name that nothing declares.
    Unknown(TypeName),
}

impl Collection {
    pub(crate) fn named(ctx: &Context, name: TypeName) -> Self {
        match BuiltinHome::class(name.get(ctx)) {
            Some(home) => Self::Native(home),
            None if name.get(ctx) == "Iterable" => Self::Iterable,
            None => Self::Unknown(name),
        }
    }

    pub(crate) fn record(self) -> Option<IterableRecord> {
        match self {
            Self::Native(home) => CollectionKind::of_home(home).map(IterableRecord::Collection),
            Self::Iterator(view) => Some(IterableRecord::Iterator(view)),
            Self::Iterable | Self::Unknown(_) => None,
        }
    }

    fn home(self) -> Option<BuiltinHome> {
        match self {
            Self::Native(home) => Some(home),
            Self::Iterator(view) => Some(view.home()),
            Self::Iterable | Self::Unknown(_) => None,
        }
    }
}

mod form;
pub(crate) use form::{Callee, INITIAL_KINDS, Layout, ScalarEquality, TyKind, scalar_equality};

impl From<Layout> for TyKind {
    fn from(layout: Layout) -> Self {
        Self::Layout(layout)
    }
}

impl TyKind {
    pub(crate) fn iterator_view(self) -> Option<IteratorView> {
        match self {
            Self::Layout(Layout::Collection {
                class: Collection::Iterator(view),
                ..
            }) => Some(view),
            _ => None,
        }
    }

    /// The generator class of a declared type, with what it yields.
    pub(crate) fn generator(self) -> Option<(GeneratorKind, TypeListId)> {
        let Self::Layout(Layout::Collection {
            class: Collection::Native(home),
            slots,
        }) = self
        else {
            return None;
        };
        Some((GeneratorKind::of_home(home)?, slots))
    }

    /// A dynamic object whose elements have a known type.
    pub(crate) fn is_dynamic_view(self) -> bool {
        self.generator().is_some()
            || matches!(
                self,
                Self::Layout(Layout::Collection {
                    class: Collection::Iterable,
                    ..
                })
            )
    }

    /// The prototype of a built-in instance.
    pub(crate) fn home(self) -> Option<BuiltinHome> {
        match self {
            Self::Native(home) => Some(home),
            Self::Layout(Layout::Collection { class, .. }) => class.home(),
            _ => None,
        }
    }

    /// The kind of a built-in instance.
    pub(crate) fn native(self) -> Option<perry_mir::ValueKind> {
        match self {
            Self::Regex(_) => Some(perry_mir::ValueKind::Regex),
            Self::Native(home) => perry_mir::ValueKind::of_home(home),
            _ => None,
        }
    }

    pub(crate) fn typed_array(self) -> Option<&'static perry_mir::TypedArrayOps> {
        self.native()?.typed_array()
    }
}

impl Ty {
    /// The type of a primitive annotation.
    pub(crate) fn primitive(ty: &perry_hir::types::Type) -> Option<Self> {
        use perry_hir::types::Type;
        Some(match ty {
            Type::Never => Self::NEVER,
            Type::Void => Self::VOID,
            Type::Null => Self::NULL,
            Type::Boolean => Self::BOOLEAN,
            Type::Number => Self::NUMBER,
            Type::Int32 => Self::INT32,
            Type::BigInt => Self::BIGINT,
            Type::String => Self::STRING,
            Type::Symbol => Self::SYMBOL,
            _ => return None,
        })
    }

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
pub(crate) struct LocalInfo<'h> {
    pub(crate) sharing: Sharing,
    pub(crate) rebinding: Rebinding,
    pub(crate) capture: Capture,
    pub(crate) initial: InitialValue,
    pub(crate) role: Option<crate::hir_compat::Binding>,
    pub(crate) element: Option<usize>,
    pub(crate) span: Option<swc_common::Span>,
    pub(crate) id: LocalId,
    pub(crate) owner: TemplateId,
    pub(crate) written: &'h perry_hir::types::Type,
    /// The initializer that gives an unannotated binding its declared type. It reads only
    /// bindings defined before this one.
    pub(in crate::engine) source: Option<&'h perry_hir::ir::Expr>,
    pub(crate) storage: LocalStorage,
    pub(crate) flags: LocalFlags,
}

impl LocalInfo<'_> {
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

    /// Whether the source writes the type, which HIR infers otherwise.
    pub(in crate::engine) fn annotated(&self) -> bool {
        if self.flags.contains(LocalFlags::PARAM) {
            self.flags.contains(LocalFlags::PARAM_ANNOTATED)
        } else {
            self.flags.is_explicit() || self.flags.contains(LocalFlags::STATIC_FIELD)
        }
    }

    /// Whether values alone decide the type.
    pub(in crate::engine) fn untyped(&self) -> bool {
        use perry_hir::types::Type;
        matches!(self.written, Type::Any | Type::Unknown)
    }

    pub(in crate::engine) fn implicit_parameter(&self) -> bool {
        self.flags.contains(LocalFlags::PARAM) && !self.annotated() && self.untyped()
    }

    pub(crate) fn declared_dynamic(&self) -> bool {
        self.flags.is_explicit() && self.annotated() && self.untyped()
    }

    pub(crate) fn starts_undefined(&self) -> bool {
        self.initial == InitialValue::Undefined
    }

    pub(crate) fn infers_assignments(&self) -> bool {
        self.starts_undefined() && self.flags.contains(LocalFlags::INFERRED)
    }
}
