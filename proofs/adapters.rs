#![verus::trusted]
use vstd::{prelude::*, std_specs::core::IndexSpecImpl};
use std::marker::PhantomData;

macro_rules! ids {
    ($($name:ident)*) => { verus! { $(
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, StructuralEq)]
        pub struct $name(pub u32);
        impl Idx for $name {
            open spec fn at(self) -> usize { self.0 as usize }
            fn index(self) -> usize { self.0 as usize }
        }
    )* } };
}
ids!(ClassId InstanceId InvocationId LocId TemplateId Ty ExprIdx InventoryId NameId OriginId OriginSetId LocalIdx TypeName TypeListId PropertiesId CasesId ClassInstId FuncIdentity ObjectId BuiltinHome IteratorView);
pub type LocalId = u32;

pub type HashMap<K, V> = std::collections::HashMap<K, V>;

verus! {
global size_of usize == 8;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, StructuralEq)]
pub enum Collection { Native(BuiltinHome), Iterator(IteratorView), Iterable, Unknown(TypeName) }

#[allow(non_upper_case_globals)]
impl BuiltinHome { pub const Uint8ArrayPrototype: Self = Self(0); }

pub trait Idx: Copy {
    spec fn at(self) -> usize;
    #[verifier::when_used_as_spec(at)]
    fn index(self) -> (i: usize) returns self.at();
}

#[verifier::reject_recursive_types(I)]
pub struct IdxVec<I, T> { pub data: Vec<T>, pub key: PhantomData<I> }
impl<I, T> View for IdxVec<I, T> {
    type V = Seq<T>;
    open spec fn view(&self) -> Seq<T> { self.data@ }
}
impl<I, T> Default for IdxVec<I, T> {
    fn default() -> Self { IdxVec { data: Vec::new(), key: PhantomData } }
}
impl<I, T> IdxVec<I, T> {
    pub fn push(&mut self, x: T) ensures final(self)@ == old(self)@.push(x) { self.data.push(x); }
}
impl<I: Idx, T> IndexSpecImpl<I> for IdxVec<I, T> {
    open spec fn index_req(&self, i: &I) -> bool { i.at() < self@.len() }
}
impl<I: Idx, T> std::ops::Index<I> for IdxVec<I, T> {
    type Output = T;
    fn index(&self, i: I) -> (out: &T) ensures *out == self@[i.at() as int] { &self.data[i.index()] }
}
impl<I: Idx, T> std::ops::IndexMut<I> for IdxVec<I, T> {
    fn index_mut(&mut self, i: I) -> (out: &mut T)
        ensures *out == old(self)@[i.at() as int], final(self)@ == old(self)@.update(i.at() as int, *final(out)),
    { &mut self.data[i.index()] }
}

pub ghost struct Trace<T> { pub items: Seq<T>, pub offers: nat, pub reads: nat }
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Log<T>(PhantomData<T>);
impl<T> View for Log<T> { type V = Trace<T>; uninterp spec fn view(&self) -> Trace<T>; }
impl<T> Default for Log<T> {
    #[verifier::external_body]
    fn default() -> (out: Self) ensures out@ == (Trace { items: Seq::<T>::empty(), offers: 0, reads: 0 }) { unimplemented!() }
}
impl<T: Copy> Log<T> {
    #[verifier::external_body]
    pub fn insert(&mut self, x: T) -> (fresh: bool)
        ensures fresh == !old(self)@.items.contains(x), final(self)@.items.len() <= usize::MAX,
            final(self)@ == (Trace {
                items: if fresh { old(self)@.items.push(x) } else { old(self)@.items },
                offers: old(self)@.offers + 1, reads: old(self)@.reads }),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn len(&self) -> (n: usize) ensures n == self@.items.len() { unimplemented!() }
    #[verifier::external_body]
    pub fn read(&mut self, i: usize) -> (x: T)
        requires i < old(self)@.items.len(),
        ensures x == old(self)@.items[i as int],
            final(self)@ == (Trace { reads: old(self)@.reads + 1, ..old(self)@ }),
    { unimplemented!() }
}

#[verifier::external_body]
pub struct BitSet;
impl View for BitSet { type V = Set<usize>; uninterp spec fn view(&self) -> Set<usize>; }
impl Default for BitSet {
    #[verifier::external_body]
    fn default() -> (s: Self) ensures s@ == Set::<usize>::empty() { unimplemented!() }
}
impl BitSet {
    #[verifier::external_body]
    pub fn contains(&self, i: usize) -> bool returns self@.contains(i) { unimplemented!() }
    #[verifier::external_body]
    pub fn insert(&mut self, i: usize) -> (fresh: bool) ensures fresh == !old(self)@.contains(i), final(self)@ == old(self)@.insert(i) { unimplemented!() }
    #[verifier::external_body]
    pub fn remove(&mut self, i: usize) -> (found: bool) ensures found == old(self)@.contains(i), final(self)@ == old(self)@.remove(i) { unimplemented!() }
}

pub uninterp spec fn before<T>(a: T, b: T) -> bool;
pub open spec fn ordered<T>(s: Seq<T>) -> bool { forall |i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] == #[trigger] s[j] || before(s[i], s[j]) }
pub assume_specification<T: Ord>[ <[T]>::binary_search ](s: &[T], x: &T) -> (r: Result<usize, usize>)
    requires ordered(s@),
    ensures match r {
        Ok(i) => i < s@.len() && s@[i as int] == *x,
        Err(i) => i <= s@.len() && !s@.contains(*x) && ordered(s@.insert(i as int, *x)),
    };
}
verus! {
pub struct ShapeReads;

/// An interned type or list never changes, and one table serves the compilation.
pub uninterp spec fn form<K>(ty: Ty) -> K;
pub uninterp spec fn items(list: TypeListId) -> Seq<Ty>;
pub uninterp spec fn props(list: PropertiesId) -> Seq<ObjectProp>;
/// The object that an object is once all merges are done.
pub uninterp spec fn root(object: ObjectId) -> nat;
pub trait Kind: Sized {
    type Layout;
    type Callee;
    /// The kind of an object with this layout, or of one that holds nothing yet.
    spec fn held(layout: Option<Self::Layout>) -> Self;
    spec fn callee(self) -> Option<Self::Callee>;
    spec fn built_in() -> Seq<Self>;
    spec fn sound(self) -> bool;
    spec fn object(self) -> Option<ObjectId>;
    spec fn union(self) -> bool;
    /// The kind has slots, whose types can become one with others.
    spec fn slotted(self) -> bool;
}
/// The function that an object is from its creation on.
pub uninterp spec fn runs<K: Kind>(object: ObjectId) -> Option<K::Callee>;
/// The kind with the types that its slots have once all merges are done.
pub uninterp spec fn settled<K: Kind>(kind: K) -> K;
pub trait Contents: Kind {
    spec fn same(a: Ty, b: Ty) -> bool;
    /// Only the names of the types in the slots differ.
    spec fn alike(self, other: Self) -> bool;
}
#[verifier::external_body]
pub broadcast proof fn built_in<K: Kind>(i: u32) requires i < K::built_in().len(), ensures #[trigger] form::<K>(Ty(i)) == K::built_in()[i as int] {}
#[verifier::external_body]
pub broadcast proof fn sound<K: Kind>(ty: Ty) ensures (#[trigger] form::<K>(ty)).sound() {}
#[verifier::external_body]
pub proof fn unique<K: Kind>(a: Ty, b: Ty) requires form::<K>(a) == form::<K>(b), ensures a == b {}
/// Merged objects have one type, and each type with a slot for one of them follows.
#[verifier::external_body]
pub broadcast proof fn follows<K: Contents>(t: &Table<K>, ty: Ty)
    ensures
        #![trigger t.now(ty)]
        K::same(ty, t.now(ty)), t.now(t.now(ty)) == t.now(ty), t.look(ty).sound(),
        form::<K>(ty).object().is_some() ==> form::<K>(t.now(ty)).object().is_some(),
        form::<K>(ty).object().is_none() && !form::<K>(ty).slotted() ==> t.now(ty) == ty,
        form::<K>(ty).slotted() && !form::<K>(ty).union() ==> form::<K>(ty).alike(form(t.now(ty))),
        form::<K>(t.now(ty)).object() matches Some(o) ==> K::held(t.row(o)).callee() == runs::<K>(o),
{}
pub struct Objects { pub outgrown: Vec<Ty> }
pub struct Table<K> { pub scratch: Vec<Ty>, pub objects: Objects, pub kinds: PhantomData<K> }
impl<K: Contents> Table<K> {
    pub uninterp spec fn spelling(&self, name: NameId) -> Seq<u8>;
    pub uninterp spec fn now(&self, ty: Ty) -> Ty;
    pub uninterp spec fn row(&self, object: ObjectId) -> Option<K::Layout>;
    pub open spec fn look(&self, ty: Ty) -> K { match form::<K>(self.now(ty)).object() { Some(o) => K::held(self.row(o)), None => form(self.now(ty)) } }
    pub open spec fn names(&self, ty: Ty) -> bool { form::<K>(self.now(ty)).object().is_some() }
    pub open spec fn extends(&self, before: &Self) -> bool { before.objects.outgrown@.is_prefix_of(self.objects.outgrown@) }
    #[verifier::external_body]
    pub fn bytes(&self, name: NameId) -> (s: &[u8]) ensures s@ == self.spelling(name) { unimplemented!() }
    #[verifier::external_body]
    pub fn numeric(&self, name: NameId) -> bool returns numeral(self.spelling(name)) { unimplemented!() }
    #[verifier::external_body]
    pub fn canonical(&self, ty: Ty) -> Ty returns self.now(ty) { unimplemented!() }
    #[verifier::external_body]
    pub fn form(&self, ty: Ty) -> K returns form::<K>(self.now(ty)) { unimplemented!() }
    #[verifier::external_body]
    pub fn choices(&self, ty: Ty) -> (out: (&Ty, K)) ensures *out.0 == self.now(ty), out.1 == form::<K>(self.now(ty)) { unimplemented!() }
    #[verifier::external_body]
    pub fn kind(&self, ty: Ty) -> K returns self.look(ty) { unimplemented!() }
    #[verifier::external_body]
    pub fn callee(&self, ty: Ty) -> Option<K::Callee>
        returns match form::<K>(self.now(ty)).object() { Some(o) => runs::<K>(o), None => None },
    { unimplemented!() }
    #[verifier::external_body]
    pub fn peer(&self, members: &[Ty], count: usize, ty: Ty) -> (out: Option<Ty>)
        requires count <= members@.len(),
        ensures out matches Some(p) ==> self.names(ty) && self.names(p) && members@.take(count as int).contains(p),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn link(&mut self, left: Ty, right: Ty)
        requires old(self).names(left), old(self).names(right),
        ensures K::same(left, right), final(self).extends(old(self)),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn settle(&mut self) ensures final(self).extends(old(self)) { unimplemented!() }
    #[verifier::external_body]
    pub fn enter_write(&self, writing: bool) -> bool { unimplemented!() }
    #[verifier::external_body]
    pub fn ty_slice(&self, list: TypeListId) -> (out: &[Ty]) ensures out@ == items(list) { unimplemented!() }
    #[verifier::external_body]
    pub fn object_slice(&self, list: PropertiesId) -> (out: &[ObjectProp]) ensures out@ == props(list) { unimplemented!() }
    #[verifier::external_body]
    pub fn type_list(&mut self, members: &[Ty]) -> (out: TypeListId) ensures items(out) == members@, final(self).objects == old(self).objects { unimplemented!() }
    #[verifier::external_body]
    pub fn intern_properties(&mut self, fields: &[ObjectProp]) -> (out: PropertiesId) ensures props(out) == fields@, final(self).objects == old(self).objects { unimplemented!() }
    #[verifier::external_body]
    pub fn intern_kind(&mut self, kind: K) -> (out: Ty)
        requires kind.sound(),
        ensures exists |ty: Ty| #[trigger] form::<K>(ty) == kind && out == final(self).now(ty), final(self).objects == old(self).objects,
    { unimplemented!() }
    #[verifier::external_body]
    pub fn intern_symbol(&mut self, ctx: &context::Context, name: TypeName) -> (out: NameId) ensures final(self).spelling(out) == text(name) { unimplemented!() }
}
pub uninterp spec fn numeral(key: Seq<u8>) -> bool;
pub uninterp spec fn text(name: TypeName) -> Seq<u8>;
#[verifier::external_body]
pub broadcast proof fn interned<K: Contents>(t: &Table<K>, a: NameId, b: NameId)
    ensures #[trigger] t.spelling(a) == #[trigger] t.spelling(b) ==> a == b,
{}

#[derive(Clone, Copy)]
pub struct Supplied<'a, V> { pub args: &'a [V], pub spread: Option<usize> }
#[derive(Clone, Copy)]
pub struct Invocation(u8);
impl Invocation {
    pub uninterp spec fn native(self, runtime: bool) -> bool;
    pub uninterp spec fn dispatched(self) -> bool;
    #[verifier::external_body]
    pub fn runs_natively(self, runtime: bool) -> bool returns self.native(runtime) { unimplemented!() }
    #[verifier::external_body]
    pub fn boxed(self) -> bool returns self.dispatched() { unimplemented!() }
}
}
pub mod sealed { pub(crate) trait MintIdx: super::Idx { fn from_usize(n: usize) -> Self; } }
pub mod context { use vstd::prelude::*; verus! { pub struct Context; } }
pub mod origins { pub(crate) use super::ShapeReads; }
pub mod log { pub(crate) use super::Log; }
verus! {
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct HSet<T>(PhantomData<T>);
impl<T> View for HSet<T> { type V = Set<T>; uninterp spec fn view(&self) -> Set<T>; }
impl<T> Default for HSet<T> {
    #[verifier::external_body]
    fn default() -> (s: Self) ensures s@ == Set::<T>::empty() { unimplemented!() }
}
impl<T> HSet<T> {
    #[verifier::external_body]
    pub fn insert(&mut self, x: T) -> (fresh: bool) ensures fresh == !old(self)@.contains(x), final(self)@ == old(self)@.insert(x) { unimplemented!() }
    #[verifier::external_body]
    pub fn remove(&mut self, x: &T) -> (found: bool) ensures found == old(self)@.contains(*x), final(self)@ == old(self)@.remove(*x) { unimplemented!() }
}
}
verus! {
pub struct FxBuildHasher;
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct IndexSet<T, S>(PhantomData<(T, S)>);
impl<T, S> View for IndexSet<T, S> { type V = Set<T>; uninterp spec fn view(&self) -> Set<T>; }
impl<T, S> IndexSet<T, S> {
    #[verifier::external_body]
    pub fn insert(&mut self, x: T) -> (fresh: bool) ensures fresh == !old(self)@.contains(x), final(self)@ == old(self)@.insert(x) { unimplemented!() }
}
}
pub mod utils { pub mod table { pub use super::super::HSet; } }
verus! {
#[derive(Clone, Copy, PartialEq, Eq, StructuralEq)]
pub struct ObjectProp { pub name: NameId, pub ty: Ty, pub optional: bool, pub readonly: bool }
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, StructuralEq)]
pub struct TypeHandle(u32);
#[derive(Clone, Copy)]
pub struct RecordType;
#[derive(Clone, Copy)]
pub struct TypedHandle<T>(pub T);
}
pub type TypePair = (TypeHandle, TypeHandle);
pub mod r#type { pub use super::{TypeHandle, TypedHandle}; }
pub mod lowering {
    use vstd::prelude::*;
    pub use super::{TypeHandle, context::Context};
    verus! {
    #[verifier::external_body]
    #[derive(Clone, Copy)]
    pub struct Value;
    pub struct Diagnostic;
    pub type Result<T> = std::result::Result<T, Diagnostic>;
    #[verifier::external_body]
    pub struct FunctionBuilder<'s, 'm>(std::marker::PhantomData<(&'s (), &'m ())>);
    /// The object or function that the value refers to at run time.
    pub uninterp spec fn object(v: Value) -> nat;
    impl FunctionBuilder<'_, '_> {
        #[verifier::external_body]
        pub fn view(&mut self, ctx: &mut Context, value: Value, target: TypeHandle) -> (out: Option<Value>)
            ensures out matches Some(v) ==> object(v) == object(value)
        { unimplemented!() }
    }
    }
}
pub mod heap_reads {
    use vstd::prelude::*;
    pub(crate) use self as read;
    verus! {
    pub type Json = usize;
    pub type Name = u32;
    #[derive(Clone, Copy)]
    pub struct Entry { pub slot: Json, pub attributes: u32 }
    pub enum Access { Read(Name) }
    pub uninterp spec fn live(v: Json) -> bool;
    pub uninterp spec fn rank(v: Json) -> nat;
    pub uninterp spec fn own(v: Json, n: Name) -> Option<Entry>;
    pub uninterp spec fn parent(v: Json) -> Json;
    pub uninterp spec fn view_element(v: Json, n: Name) -> bool;
    pub uninterp spec fn readable(v: Json, n: Name) -> bool;
    pub uninterp spec fn kind(v: Json) -> u32;
    pub uninterp spec fn absent(kind: u32) -> bool;
    #[verifier::external_body]
    pub fn tag(v: Json) -> (t: u32) ensures t == kind(v), absent(t) == !live(v) { unimplemented!() }
    #[verifier::external_body]
    pub fn nullish(t: u32) -> (name: Option<&'static str>) ensures name.is_some() == absent(t) { unimplemented!() }
    #[verifier::external_body]
    pub fn checked(v: Json, access: Access) -> bool returns readable(v, access->Read_0) { unimplemented!() }
    #[verifier::external_body]
    pub fn local(v: Json, n: Name) -> Option<Entry> returns own(v, n) { unimplemented!() }
    #[verifier::external_body]
    pub fn names_view_element(v: Json, n: Name) -> bool returns view_element(v, n) { unimplemented!() }
    #[verifier::external_body]
    pub fn prototype(v: Json) -> (p: Json) requires live(v) ensures p == parent(v), rank(p) < rank(v) { unimplemented!() }
    }
}
verus! {
pub uninterp spec fn float(bits: u64) -> f64;
pub assume_specification[ f64::from_bits ](bits: u64) -> f64 returns float(bits);
/// The integer that a number denotes, unless it is a negative zero.
pub uninterp spec fn whole(number: f64) -> Option<i128>;
#[verifier::external_body]
pub fn integer_literal(number: f64) -> Option<i128> returns whole(number) { unimplemented!() }
pub assume_specification<T>[ std::slice::from_ref::<T> ](x: &T) -> (s: &[T]) ensures s@ == seq![*x];
pub assume_specification<T: Default>[ std::mem::take::<T> ](x: &mut T) -> (out: T) ensures out == *old(x);
#[verifier::reject_recursive_types(F)]
pub struct Facts<L, F> { pub values: L, pub marked: Ghost<Set<F>> }
impl<L, F> Facts<L, F> {
    #[verifier::external_body]
    pub fn mark(&mut self, fact: F) ensures final(self).values == old(self).values, final(self).marked@ == old(self).marked@.insert(fact) { unimplemented!() }
}
}
