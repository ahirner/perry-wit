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
ids!(ClassId InstanceId InvocationId LocId TemplateId Ty ExprIdx InventoryId NameId OriginId OriginSetId LocalIdx);
pub type LocalId = u32;

pub type HashMap<K, V> = std::collections::HashMap<K, V>;

verus! {
global size_of usize == 8;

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
    #[verifier::external_body]
    pub fn set(&mut self, i: usize, x: T)
        requires i < old(self)@.items.len(),
        ensures final(self)@ == (Trace { items: old(self)@.items.update(i as int, x), ..old(self)@ }),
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
impl Ty { pub const BOTTOM: Self = Ty(0); pub const NEVER: Self = Ty(1); pub const BOOLEAN: Self = Ty(2);
    pub const STRING: Self = Ty(3); pub const DYNAMIC: Self = Ty(4); }
pub struct ShapeReads;

#[verifier::external_body]
pub struct TypeTable;
#[derive(Clone, Copy)]
pub enum TyKind { Object { props: u32, index: Option<Ty> }, ClassInst(u32), Literal(u32), Other }
impl TypeTable {
    pub uninterp spec fn spelling(&self, name: NameId) -> Seq<u8>;
    #[verifier::external_body]
    pub fn bytes(&self, name: NameId) -> (s: &[u8]) ensures s@ == self.spelling(name) { unimplemented!() }
    #[verifier::external_body]
    pub fn numeric(&self, name: NameId) -> bool returns numeral(self.spelling(name)) { unimplemented!() }
    #[verifier::external_body]
    pub fn kind(&self, ty: Ty) -> TyKind { unimplemented!() }
    #[verifier::external_body]
    pub fn intern_symbol(&mut self, ctx: &context::Context, name: u32) -> NameId { unimplemented!() }
}
pub uninterp spec fn numeral(key: Seq<u8>) -> bool;
#[verifier::external_body]
pub broadcast proof fn interned(t: &TypeTable, a: NameId, b: NameId)
    ensures #[trigger] t.spelling(a) == #[trigger] t.spelling(b) ==> a == b,
{}
pub uninterp spec fn array_position(key: Seq<u8>) -> Option<u32>;
#[verifier::external_body]
pub fn array_index(key: &[u8]) -> Option<u32> returns array_position(key@) { unimplemented!() }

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
#[verifier::external_body]
pub fn supplied<'a, V>(args: &'a [V], spread: Option<usize>) -> (&'a [V], Option<&'a [V]>) { unimplemented!() }
}
pub mod sealed { pub(crate) trait MintIdx: super::Idx { fn from_usize(n: usize) -> Self; } }
pub mod context { use vstd::prelude::*; verus! { pub struct Context; } }
pub mod origins { pub(crate) use super::ShapeReads; }
pub mod log { pub(crate) use super::Log; }
pub mod rows {
    pub use super::Log as Rows;
    use vstd::prelude::*;
    verus! {
    pub assume_specification<T: core::marker::PointeeSized>[ <*mut T>::is_null ](p: *mut T) -> bool returns p@.addr == 0;
    pub uninterp spec fn hashed(addr: usize) -> usize;
    #[verifier::external_body]
    pub fn hash(key: *mut u8) -> usize returns hashed(key@.addr) { unimplemented!() }
    }
}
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
pub mod utils { pub mod table { pub use super::super::HSet; } }
verus! {
#[derive(Clone, Copy, PartialEq, Eq, StructuralEq)]
pub struct ObjectProp { pub name: NameId, pub ty: Ty, pub optional: bool, pub readonly: bool }
impl TypeTable {
    pub uninterp spec fn fields(&self, ty: Ty) -> Option<Seq<ObjectProp>>;
    pub uninterp spec fn pairs(&self, a: Ty, b: Ty, widen: bool) -> bool;
    /// The alternatives of a union, or the type itself.
    pub uninterp spec fn members(&self, ty: Ty) -> Seq<Ty>;
    #[verifier::external_body]
    pub fn alternatives<'t>(&'t self, ty: &'t Ty) -> (out: &'t [Ty]) ensures out@ == self.members(*ty) { unimplemented!() }
    pub uninterp spec fn joins(&self, a: Ty, b: Ty, j: Ty) -> bool;
    pub open spec fn grows(&self, z: &Self) -> bool {
        &&& forall |t: Ty| (#[trigger] self.fields(t)).is_some() ==> z.fields(t) == self.fields(t)
        &&& forall |a: Ty, b: Ty, j: Ty| self.joins(a, b, j) ==> #[trigger] z.joins(a, b, j)
    }
    #[verifier::external_body]
    pub fn record_fields(&self, ty: Ty) -> (out: Option<&[ObjectProp]>)
        ensures match out { Some(f) => self.fields(ty) == Some(f@), None => self.fields(ty).is_none() }
    { unimplemented!() }
    #[verifier::external_body]
    pub fn pairable(&self, a: Ty, b: Ty, widen: bool) -> bool returns self.pairs(a, b, widen) { unimplemented!() }
    #[verifier::external_body]
    pub fn join(&mut self, a: Ty, b: Ty) -> (j: Ty) ensures old(self).grows(final(self)), final(self).joins(a, b, j) { unimplemented!() }
    #[verifier::external_body]
    pub fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> (out: Ty)
        ensures old(self).grows(final(self)), final(self).fields(out) == Some(fields@)
    { unimplemented!() }
}
#[derive(Clone, Copy, PartialEq, Eq, StructuralEq)]
pub struct TypeHandle(u32);
#[derive(Clone, Copy)]
pub struct RecordType;
#[derive(Clone, Copy)]
pub struct TypedHandle<T>(pub T);
}
pub type TypePair = (TypeHandle, TypeHandle);
pub mod r#type { pub use super::{TypeHandle, TypedHandle}; }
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
    pub uninterp spec fn overridden(holder: Json, attributes: u32) -> bool;
    pub const STRING: u32 = 4;
    impl Entry {
        /// The value of a data property. An accessor has none.
        pub uninterp spec fn data(self) -> Option<Json>;
        pub open spec fn is_text(self) -> bool { self.data() matches Some(v) && kind(v) == STRING }
        #[verifier::external_body]
        pub fn data_value(self) -> Option<Json> returns self.data() { unimplemented!() }
    }
    #[verifier::external_body]
    pub fn is_override(holder: Json, attributes: u32) -> bool returns overridden(holder, attributes) { unimplemented!() }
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
pub mod heap {
    use vstd::prelude::*;
    verus! {
    pub uninterp spec fn strong(object: usize) -> Set<usize>;
    pub uninterp spec fn weak(object: usize) -> Set<(usize, usize)>;
    pub uninterp spec fn permanent(object: usize) -> bool;
    pub open spec fn alive(marked: Set<usize>, key: usize) -> bool { permanent(key) || marked.contains(key) }
    pub open spec fn strongly_closed(s: Set<usize>) -> bool { forall |o: usize, p: usize| #[trigger] s.contains(o) && #[trigger] strong(o).contains(p) ==> s.contains(p) }
    pub struct Marks { pub marked: Set<usize>, pub scanned: Set<usize>, pub unseen: nat }
    impl Marks {
        /// A scanned entry waits unless its key is alive and its value marked.
        pub open spec fn holds(self, pending: Seq<Weak>) -> bool {
            &&& self.scanned.subset_of(self.marked)
            &&& forall |e: (usize, usize)| #[trigger] waits(pending, e) ==> exists |o: usize| self.marked.contains(o) && #[trigger] weak(o).contains(e)
            &&& forall |o: usize, e: (usize, usize)| #[trigger] self.scanned.contains(o) && #[trigger] weak(o).contains(e) ==> alive(self.marked, e.0) && self.marked.contains(e.1) || waits(pending, e)
        }
    }
    pub open spec fn waits(pending: Seq<Weak>, e: (usize, usize)) -> bool { exists |i: int| 0 <= i < pending.len() && (#[trigger] pending[i])@ == e }
    #[verifier::external_body]
    pub struct Collector(());
    impl View for Collector { type V = Marks; uninterp spec fn view(&self) -> Marks; }
    #[verifier::external_body]
    pub struct Weak(());
    impl View for Weak { type V = (usize, usize); uninterp spec fn view(&self) -> (usize, usize); }
    impl Weak {
        #[verifier::external_body]
        pub fn key(&self) -> (key: *mut u8) ensures key@.addr == self@.0 { unimplemented!() }
        #[verifier::external_body]
        pub fn value(&self) -> (value: *mut u8) ensures value@.addr == self@.1 { unimplemented!() }
    }
    impl Collector {
        #[verifier::external_body]
        pub fn lives(&self, key: *mut u8) -> bool returns alive(self@.marked, key@.addr) { unimplemented!() }
        #[verifier::external_body]
        pub fn mark(&mut self, object: *mut u8) ensures final(self)@ == (Marks { marked: old(self)@.marked.insert(object@.addr), ..old(self)@ }) { unimplemented!() }
        #[verifier::external_body]
        pub fn trace(&mut self, pending: &mut Vec<Weak>)
            requires old(self)@.holds(old(pending)@),
            ensures final(self)@.holds(final(pending)@), final(self)@.scanned == final(self)@.marked, strongly_closed(final(self)@.marked), old(self)@.marked.subset_of(final(self)@.marked),
                forall |s: Set<usize>| #[trigger] strongly_closed(s) && old(self)@.marked.subset_of(s) ==> final(self)@.marked.subset_of(s),
                final(self)@.unseen + final(pending)@.len() == old(self)@.unseen + old(pending)@.len(),
        { unimplemented!() }
    }
    }
}
