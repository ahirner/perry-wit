#![verus::trusted]
pub(crate) type TypeName = u32;
pub(crate) mod source { pub(crate) use crate::ClassId; }
pub(crate) type CasesId = u32;
pub(crate) type ClassInstId = u32;
pub(crate) type PropertiesId = u32;
pub(crate) type RegexShape = u32;
#[vstd::prelude::verus_verify]
mod forms {
    use vstd::prelude::*;
    include!("../crates/perry-frontend/src/engine/types/idx/kind.rs");
}
pub(crate) use forms::{TyKind,CellKind,ObjectProp,CaptureOwner,FuncIdentity};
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
ids!(ClassId TypeListId InstanceId InvocationId LocId TemplateId Ty InventoryId NameId OriginId LocalIdx);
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
    fn default() -> (t:Self) ensures t@.len()==0 { IdxVec { data: Vec::new(), key: PhantomData } }
}
macro_rules! slots {
    ($id:ident) => { verus! { impl<T> IdxVec<$id, T> {
    pub fn push(&mut self, value: T) -> (id: $id)
        requires old(self)@.len() <= u32::MAX,
        ensures id.0 == old(self)@.len(), final(self)@ == old(self)@.push(value),
    {
        let id = $id(self.data.len() as u32);
        self.data.push(value);
        id
    }
}
 } };
}
slots!(InventoryId);
slots!(OriginId);
slots!(InstanceId);
impl<I,T> IdxVec<I,T> {
    pub fn len(&self)->(n:usize) ensures n==self@.len() { self.data.len() }
}
impl<T> IdxVec<TemplateId,T> {
    pub fn id_at(&self,i:usize)->(id:TemplateId)
        requires i<self@.len(),i<=u32::MAX,
        ensures id.0==i
    { TemplateId(i as u32) }
}
impl<T> IdxVec<InstanceId,T> {
    pub fn id_at(&self,i:usize)->(id:InstanceId)
        requires i<self@.len(),i<=u32::MAX,
        ensures id.0==i
    { InstanceId(i as u32) }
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

pub ghost struct Trace<T> { pub items: Seq<T>, pub offers: nat, pub reads: Seq<T> }
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Log<T>(PhantomData<T>);
impl<T> View for Log<T> { type V = Trace<T>; uninterp spec fn view(&self) -> Trace<T>; }
impl<T> Default for Log<T> {
    #[verifier::external_body]
    fn default() -> (out: Self) ensures out@ == (Trace { items: Seq::<T>::empty(), offers: 0, reads: Seq::empty() }) { unimplemented!() }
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
            final(self)@ == (Trace { reads: old(self)@.reads.push(x), ..old(self)@ }),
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
pub assume_specification<T>[std::slice::from_ref](x:&T) -> (s:&[T]) ensures s@==seq![*x];
pub assume_specification<T: Ord>[ <[T]>::binary_search ](s: &[T], x: &T) -> (r: Result<usize, usize>)
    requires ordered(s@),
    ensures match r {
        Ok(i) => i < s@.len() && s@[i as int] == *x,
        Err(i) => i <= s@.len() && !s@.contains(*x) && ordered(s@.insert(i as int, *x)),
    };
}
verus! {

#[verifier::external_body]
pub struct TypeData;
pub struct TypeTable { pub scratch:Vec<Ty>, pub data:TypeData }
impl TypeData {
    pub(crate) uninterp spec fn count(self) -> nat;
    pub(crate) open spec fn retains(self,z:Self) -> bool {
        &&& self.count()<=z.count()
        &&& forall |t:Ty| t.0<self.count() ==> {
            &&& #[trigger] z.form(t)==self.form(t)
            &&& self.form(t) matches TyKind::Union(i) ==> self.members(i)==z.members(i)
        }
    }
    pub(crate) open spec fn unchanged(self,z:Self) -> bool {
        self.retains(z) && forall |p:PropertiesId| #[trigger] z.props(p)==self.props(p)
    }
    pub(crate) uninterp spec fn props(self,id:PropertiesId) -> Seq<ObjectProp>;
    pub(crate) uninterp spec fn form(self, ty:Ty) -> TyKind;
    pub(crate) uninterp spec fn members(self, span:TypeListId) -> Seq<Ty>;
}
impl TypeTable {
    pub uninterp spec fn spelling(&self, name: NameId) -> Seq<u8>;
    #[verifier::external_body]
    pub fn intern_name(&mut self, n:&str) -> (id:NameId)
        ensures final(self).spelling(id)==vstd::utf8::encode_utf8(n@)
    { unimplemented!() }
    #[verifier::external_body]
    pub fn bytes(&self, name: NameId) -> (s: &[u8]) ensures s@ == self.spelling(name) { unimplemented!() }
    #[verifier::external_body]
    pub fn numeric(&self, name: NameId) -> bool returns numeral(self.spelling(name)) { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn object_slice(&self, p:PropertiesId) -> (s:&[ObjectProp]) ensures s@==self.data.props(p) { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn intern_properties(&mut self, props:&[ObjectProp]) -> (id:PropertiesId)
        ensures final(self).data.props(id)==props@, old(self).data.retains(final(self).data)
    { unimplemented!() }
    pub(crate) open spec fn form(&self, ty:Ty) -> TyKind { self.data.form(ty) }
    pub(crate) open spec fn members(&self, span:TypeListId) -> Seq<Ty> { self.data.members(span) }
    #[verifier::external_body]
    pub(crate) fn type_list(&mut self, s:&[Ty]) -> (span:TypeListId)
        ensures final(self).members(span)==s@, old(self).data.unchanged(final(self).data)
    { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn intern_kind(&mut self, form:TyKind) -> (ty:Ty)
        ensures final(self).form(ty)==form, old(self).data.unchanged(final(self).data),ty.0<final(self).data.count(), form matches TyKind::Union(s) ==>
            ty!=Ty::BOTTOM && ty!=Ty::NEVER && final(self).members(s)==old(self).members(s)
    { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn kind(&self, ty: Ty) -> TyKind returns self.form(ty) { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn ty_slice(&self, span:TypeListId) -> (s:&[Ty]) ensures s@==self.members(span) { unimplemented!() }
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

}
pub mod sealed { pub(crate) trait MintIdx: super::Idx { fn from_usize(n: usize) -> Self; } }
pub mod context { use vstd::prelude::*; verus! { pub struct Context; } }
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
pub mod utils { pub mod table { pub use super::super::HSet; } }
verus! {
#[derive(Clone, Copy, PartialEq, Eq, StructuralEq, Hash, Debug)]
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
