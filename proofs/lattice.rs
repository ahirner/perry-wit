use crate::{records::*, ObjectProp, Absent, absence::accepts};

verus! {
pub(super) open spec fn input_layout(view: Ty, stored: Ty, declared: bool, callable: bool, out: Ty) -> bool {
    &&& out == view || out == stored
    &&& declared && stored != Ty::DYNAMIC ==> out != Ty::DYNAMIC
    &&& callable ==> out == stored
    &&& !callable && (!declared || view != Ty::DYNAMIC) ==> out == view
}

pub(crate) open spec fn admits<T: RecordModel>(t: &T, p: ObjectProp, v: Observation) -> bool {
    match t.read(v, p.name) { None => p.optional, Some(value) => t.values(p.ty).contains(value) }
}

pub(crate) open spec fn record<T: RecordModel>(t: &T, r: Ty) -> bool {
    let x = t.fields(r).unwrap();
    &&& well_formed(t, x) && x.all(|p: ObjectProp| p.ty.0 < r.0)
    &&& forall |v: Observation| #[trigger] t.values(r).contains(v) <==>
        v is Other && x.all(|p: ObjectProp| admits(t, p, v))
}

partial_order!(crate::RegexShape, open self <= other {
    &&& other.global.is_some() ==> self.global == other.global
    &&& other.captures.is_some() ==> self.captures == other.captures
});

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
}
