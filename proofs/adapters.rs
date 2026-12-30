#![verus::trusted]
pub(crate) type TypeName = u32;
pub(crate) mod source { pub(crate) use crate::ClassId; }

pub(crate) type RegexShape = u32;
checked!(primitive, "../crates/perry-mir/src/primitive.rs");
pub use primitive::{Primitive,RegisterTypes};
checked!(forms, "../crates/perry-frontend/src/engine/types/idx/kind.rs");
pub(crate) use forms::{Aggregate,TyKind,ObjectProp,FuncIdentity};
use vstd::prelude::*;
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
ids!(ClassId PropertiesId TypeListId TemplateId Ty NameId LocalIdx);
pub type LocalId = u32;

pub use std::collections::HashMap;

verus! {
global size_of usize == 8;

pub trait Idx: Copy {
    spec fn at(self) -> usize;
    #[verifier::when_used_as_spec(at)]
    fn index(self) -> (i: usize) returns self.at();
}

pub struct Log<T> {
    pub items: Seq<T>,
    pub reads: Seq<T>,
    pub offers: nat,
}
impl<T> Default for Log<T> {
    #[verifier::external_body]
    fn default() -> (out: Self) ensures out == (Log { items: Seq::<T>::empty(), offers: 0, reads: Seq::empty() }) { unimplemented!() }
}
impl<T: Copy> Log<T> {
    #[verifier::external_body]
    pub fn insert(&mut self, x: T) -> (fresh: bool)
        ensures fresh == !old(self).items.contains(x), final(self).items.len() <= usize::MAX,
            *final(self) == (Log {
                items: if fresh { old(self).items.push(x) } else { old(self).items },
                offers: old(self).offers + 1, reads: old(self).reads }),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn len(&self) -> (n: usize) ensures n == self.items.len() { unimplemented!() }
    #[verifier::external_body]
    pub fn read(&mut self, i: usize) -> (x: T)
        requires i < old(self).items.len(),
        ensures x == old(self).items[i as int],
            *final(self) == (Log { reads: old(self).reads.push(x), ..*old(self) }),
    { unimplemented!() }
}

pub assume_specification<T>[std::slice::from_ref](x:&T) -> (s:&[T]) ensures s@==seq![*x];
}
verus! {

#[verifier::external_body]
pub struct TypeData;
pub struct TypeTable { pub buffer:Ty,pub views:TypeListId,pub registers:RegisterTypes,pub scratch:Vec<Ty>, pub data:TypeData }
impl TypeData {
    pub uninterp spec fn form(self, ty:Ty) -> TyKind;
    pub uninterp spec fn members(self, s:TypeListId) -> Seq<Ty>;
    pub(crate) uninterp spec fn props(self,id:PropertiesId) -> Seq<ObjectProp>;
}
impl TypeTable {
    pub open spec fn form(&self, ty:Ty)->TyKind { self.data.form(ty) }
    pub open spec fn members(&self,s:TypeListId)->Seq<Ty>{ self.data.members(s) }
    pub uninterp spec fn spelling(&self, name: NameId) -> Seq<u8>;
    #[verifier::external_body]
    pub fn intern_name(&mut self, n:&str) -> (id:NameId)
        ensures final(self).spelling(id)==vstd::utf8::encode_utf8(n@)
    { unimplemented!() }
    #[verifier::external_body]
    pub fn name_str(&self, name: NameId) -> (s: &str) ensures vstd::utf8::encode_utf8(s@) == self.spelling(name) { unimplemented!() }
    #[verifier::external_body]
    pub fn numeric(&self, name: NameId) -> bool returns numeral(self.spelling(name)) { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn object_slice(&self, p:PropertiesId) -> (s:&[ObjectProp]) ensures s@==self.data.props(p) { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn type_list(&mut self, s:&[Ty]) -> (i:TypeListId) ensures final(self).members(i)==s@
    { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn intern_kind(&mut self, form:TyKind) -> (k:Ty)
        ensures form matches TyKind::Union(i) ==> final(self).form(k)==form && k!=Ty::BOTTOM && k!=Ty::NEVER && final(self).members(i)==old(self).members(i)
    { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn kind(&self, ty: Ty) -> TyKind returns self.form(ty) { unimplemented!() }
    #[verifier::external_body]
    pub(crate) fn ty_slice(&self, span:TypeListId) -> (s:&[Ty]) ensures s@==self.members(span) { unimplemented!() }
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
// pliron::TypeHandle is one usize with derived equality and hashing.
pub type TypeHandle = usize;
pub type Intrinsic = u16;
}
pub mod r#type { pub use super::TypeHandle; }
