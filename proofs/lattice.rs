use super::Ty;
use super::records::{Observation, RecordModel};
use vstd::prelude::*;
use crate::order::Order;

verus! {
pub(crate) open spec fn admits<T: RecordModel>(t: &T, p: super::ObjectProp, v: Observation) -> bool {
    match t.read(v, p.name) { None => p.optional, Some(value) => t.values(p.ty).contains(value) }
}

pub(crate) open spec fn record<T: RecordModel>(t: &T, r: Ty) -> bool {
    let x = t.fields(r).unwrap();
    &&& forall |i: int| 0 <= i < x.len() ==> t.valid(#[trigger] x[i].ty) && x[i].ty.0 < r.0
    &&& forall |v: Observation| #[trigger] t.values(r).contains(v) <==>
        v is Other && (forall |i: int| 0 <= i < x.len() ==> admits(t, #[trigger] x[i], v))
}

impl Order for crate::RegexShape {
    open spec fn le(self, other: Self) -> bool {
        &&& other.global.is_some() ==> self.global == other.global
        &&& other.captures.is_some() ==> self.captures == other.captures
    }
    open spec fn level(self) -> nat { self.global.is_none() as nat + self.captures.is_none() as nat }
    proof fn ordered(self, b: Self, d: Self) {}
}

pub(crate) open spec fn canonical<T: RecordModel>(t: &T) -> bool {
    &&& super::form::builtins(|x: Ty| if t.valid(x) { Some(t.tag(x)) } else { None })
    &&& t.values(Ty::VOID) == ISet::empty().insert(Observation::Undefined)
    &&& t.values(Ty::NULL) == ISet::empty().insert(Observation::Null)
    &&& t.values(Ty::DYNAMIC) == ISet::full()
    &&& t.values(Ty::BOTTOM) == ISet::empty() && t.values(Ty::NEVER) == ISet::empty()
    &&& forall |a: Ty| t.valid(a) && #[trigger] t.tag(a).array() ==>
        t.values(a) == ISet::new(|v: Observation| v is Array)
    &&& forall |a: Ty| t.valid(a) && #[trigger] t.fields(a).is_some() ==> record(t, a)
}

pub(crate) open spec fn included<T: RecordModel>(t: &T, a: Ty, b: Ty) -> bool {
    t.values(a).subset_of(t.values(b))
}
pub(crate) open spec fn denotation<T: RecordModel>(t: &T, x: Seq<Ty>) -> ISet<Observation> {
    ISet::new(|v: Observation| exists |a: Ty| #![trigger x.to_set().contains(a)] #![trigger t.values(a).contains(v)]
        x.to_set().contains(a) && t.values(a).contains(v))
}
}
