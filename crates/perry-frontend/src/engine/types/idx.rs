//! Index-typed vectors, dense IDs, and canonical type keys.
use crate::shapes;
use indexmap::IndexSet;
use perry_hir::types::LocalId;

mod sealed {
    pub(crate) trait MintIdx: Copy + Eq {
        fn from_usize(n: usize) -> Self;
    }
    pub(crate) trait MintSpan: Copy + Eq {
        fn from_range(start: usize, len: usize) -> Self;
        fn range(self) -> std::ops::Range<usize>;
    }
}

pub(crate) trait Idx: Copy + Eq {
    fn index(self) -> usize;
}

/// Index-typed vector whose IDs have private fields and are minted only by [`IdxVec::push`].
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct IdxVec<I, T> {
    data: Vec<T>,
    _marker: std::marker::PhantomData<fn(I) -> I>,
}

impl<I, T> Default for IdxVec<I, T> {
    fn default() -> Self {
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
        if self.data.len() <= id.index() {
            self.data.resize_with(id.index() + 1, T::default);
        }
        &mut self[id]
    }
}

impl<I: Idx, T> std::ops::Index<I> for IdxVec<I, T> {
    type Output = T;
    fn index(&self, id: I) -> &T {
        &self.data[id.index()]
    }
}

impl<I: Idx, T> std::ops::IndexMut<I> for IdxVec<I, T> {
    fn index_mut(&mut self, id: I) -> &mut T {
        &mut self.data[id.index()]
    }
}

macro_rules! id_type {
    ($($name:ident),* $(,)?) => {
        $(
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub(crate) struct $name(u32);
            impl Idx for $name {
                fn index(self) -> usize { self.0 as usize }
            }
            impl sealed::MintIdx for $name {
                fn from_usize(n: usize) -> Self {
                    debug_assert!(u32::try_from(n).is_ok(), "index table overflow");
                    Self(n as u32)
                }
            }
        )*
    };
}

id_type!(
    ExprIdx,
    DeclaredId,
    Ty,
    TemplateId,
    InstanceId,
    ClassInstId,
    LocId,
    OriginId,
    ProjectionId,
    EdgeId,
    InvocationId,
    OriginSetId,
    NameId,
    PropertiesId,
    CasesId,
    TypeListId,
    LocalIdx,
    BoxedId,
    DispatcherId,
    TimerId,
    ArmsId,
);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct WordId(u32);

impl Idx for WordId {
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) struct OriginWord {
    index: WordId,
    bits: u32,
}

impl OriginWord {
    pub(in crate::engine) fn one(id: OriginId) -> Self {
        Self {
            index: WordId(id.0 / u32::BITS),
            bits: 1 << (id.0 % u32::BITS),
        }
    }
    pub(in crate::engine) fn ids(mut self) -> impl Iterator<Item = OriginId> {
        std::iter::from_fn(move || {
            if self.bits == 0 {
                return None;
            }
            let bit = self.bits.trailing_zeros();
            self.bits &= self.bits - 1;
            Some(OriginId(self.index.0 * u32::BITS + bit))
        })
    }
}

/// Accumulate by word. Only occupied words survive in an interned key.
#[derive(Default)]
pub(in crate::engine) struct OriginUnion {
    words: IdxVec<WordId, u32>,
    used: super::BitSet,
    key: Vec<OriginWord>,
}

impl Extend<OriginWord> for OriginUnion {
    fn extend<T: IntoIterator<Item = OriginWord>>(&mut self, words: T) {
        for word in words {
            let bits = self.words.slot(word.index);
            if *bits == 0 {
                self.used.insert(word.index.index());
            }
            *bits |= word.bits;
        }
    }
}

impl OriginUnion {
    pub(in crate::engine) fn finish(&mut self) -> &[OriginWord] {
        self.key.clear();
        self.key.extend(self.used.iter().map(|i| {
            let index = WordId(i as u32);
            OriginWord {
                index,
                bits: std::mem::take(&mut self.words[index]),
            }
        }));
        self.used.make_empty();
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
        match self.items.get_index_of(value) {
            Some(idx) => I::from_usize(idx),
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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ObjectProp {
    pub(crate) name: NameId,
    pub(crate) ty: Ty,
    pub(crate) optional: bool,
    pub(crate) readonly: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum CellKind {
    Array,
    LocalArray,
    Promise,
}
impl CellKind {
    pub(crate) fn is_array(self) -> bool {
        matches!(self, Self::Array | Self::LocalArray)
    }
    pub(crate) fn is_promise(self) -> bool {
        matches!(self, Self::Promise)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TyKind {
    Bottom,
    Open,
    Dynamic,
    Never,
    Void,
    Null,
    Boolean,
    Number,
    NumberLiteral(u64),
    BooleanLiteral(bool),
    Int32,
    BigInt,
    String,
    Symbol,
    Timer,
    Named(shapes::TypeName),
    Literal(shapes::TypeName),
    Regex(perry_mir::RegexShape),
    WitCarrier(pliron::r#type::TypeHandle),
    Variant(CasesId),
    Signature {
        params: PropertiesId,
        result: Ty,
        is_async: bool,
        is_generator: bool,
    },
    TypeVar(shapes::TypeName),
    Array(Ty),
    Cell {
        loc: LocId,
        kind: CellKind,
    },
    /// An unknown thrown value whose exception owner already holds its boxed representation.
    BoxedReason,
    /// An exception owner carrying a source-level thrown value.
    Caught(Ty),
    /// Fulfillment value and rejection reason.
    Promise(Ty, Ty),
    Tuple(TypeListId),
    Union(TypeListId),
    Generic {
        base: shapes::TypeName,
        args: TypeListId,
    },
    Object {
        props: PropertiesId,
        index: Option<Ty>,
    },
    Func(FuncIdentity),
    ClassConstructor(crate::source::ClassId),
    ClassInst(ClassInstId),
}

impl TyKind {
    pub(in crate::engine) fn is_array(self) -> bool {
        matches!(
            self,
            Self::Array(_)
                | Self::Cell {
                    kind: CellKind::Array | CellKind::LocalArray,
                    ..
                }
        )
    }

    pub(in crate::engine) fn is_promise(self) -> bool {
        matches!(
            self,
            Self::Promise(..)
                | Self::Cell {
                    kind: CellKind::Promise,
                    ..
                }
        )
    }

    pub(crate) fn scalar(self) -> Option<perry_mir::ValueKind> {
        use perry_mir::ValueKind as K;
        Some(match self {
            Self::Number | Self::NumberLiteral(_) | Self::Int32 => K::Number,
            Self::String | Self::Literal(_) => K::String,
            Self::Boolean | Self::BooleanLiteral(_) => K::Boolean,
            Self::BigInt => K::BigInt,
            _ => return None,
        })
    }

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
    pub(crate) fn absence(self) -> Option<perry_mir::Absence> {
        match self {
            Self::VOID => Some(perry_mir::Absence::Undefined),
            Self::NULL => Some(perry_mir::Absence::Null),
            _ => None,
        }
    }

    pub(crate) fn integer_value(domain: perry_contract::types::Integer) -> Self {
        if domain.bits() == 64 {
            Self::BIGINT
        } else {
            Self::NUMBER
        }
    }

    pub(crate) const BOTTOM: Self = Self(0);
    pub(crate) const OPEN: Self = Self(1);
    pub(crate) const DYNAMIC: Self = Self(2);
    pub(crate) const NEVER: Self = Self(3);
    pub(crate) const VOID: Self = Self(4);
    pub(crate) const NULL: Self = Self(5);
    pub(crate) const BOOLEAN: Self = Self(6);
    pub(crate) const NUMBER: Self = Self(7);
    pub(crate) const INT32: Self = Self(8);
    pub(crate) const BIGINT: Self = Self(9);
    pub(crate) const STRING: Self = Self(10);
    pub(crate) const SYMBOL: Self = Self(11);
    pub(crate) const TIMER: Self = Self(12);
    pub(crate) const BOXED_REASON: Self = Self(13);
    pub(in crate::engine) const DYNAMIC_ARRAY: Self = Self(14);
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
    pub(crate) fn implicit_parameter(self, param: &perry_hir::ir::Param) -> bool {
        !self.contains(Self::PARAM_ANNOTATED)
            && matches!(
                param.ty,
                perry_hir::types::Type::Any | perry_hir::types::Type::Unknown
            )
    }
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

    pub(in crate::engine) fn declared_dynamic(&self) -> bool {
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
