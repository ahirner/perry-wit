use crate::{adapters::{before, form, items, ordered}, form::{Content, TyKind, admits, all_known, named, plain, any, alternatives, canonical, carried, fits, holds_all, known, absent, lacking, single, within}, law::Order, unions::spans};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, crate::law::dominated, crate::law::reflexive, laws::sorted, laws::pushed };
use laws::{sifted, splits};
pub(super) open spec fn lacks(states: Option<Absence>, ty: Ty) -> bool { forall |v: Content| lacking(states, v) ==> #[trigger] admits(ty, v) }
mod laws {
    use super::*;
    /// The states are the excluded ones that the type admits. The present part holds everything else, and an excluded
    /// state only if the type admits every value.
    pub(crate) open spec fn splits(ty: Ty, excluded: Absence, present: Ty, states: Option<Absence>) -> bool {
        &&& forall |v: Content| admits(ty, v) ==> #[trigger] admits(present, v) || lacking(states, v)
        &&& within(present, ty) && (known(ty) ==> known(present))
        &&& forall |v: Content| #[trigger] lacking(states, v) ==> lacking(Some(excluded), v) && admits(ty, v)
        &&& forall |v: Content| lacking(Some(excluded), v) && #[trigger] admits(present, v) ==> forall |w: Content| admits(ty, w)
    }
    pub(crate) open spec fn excludes(excluded: Absence, ty: Ty) -> bool { absent(ty) matches Some(s) && s.le(excluded) }
    /// The first members, sorted into those kept and the states of the others.
    pub(crate) open spec fn sifted(members: Seq<Ty>, n: int, excluded: Absence, kept: Seq<Ty>, removed: Option<Absence>) -> bool {
        &&& ordered(kept) && forall |i: int| 0 <= i < kept.len() ==> members.contains(#[trigger] kept[i]) && !excludes(excluded, kept[i])
        &&& forall |i: int, j: int| 0 <= i < kept.len() && n <= j < members.len() ==> #[trigger] kept[i] == #[trigger] members[j] || before(kept[i], members[j])
        &&& forall |i: int| 0 <= i < n ==> if excludes(excluded, #[trigger] members[i]) { absent(members[i]).le(removed) } else { kept.contains(members[i]) }
        &&& removed matches Some(s) ==> s.le(excluded) && (!(s is Null) ==> members.contains(Ty::VOID)) && (!(s is Undefined) ==> members.contains(Ty::NULL))
    }
    pub(crate) broadcast proof fn pushed(kept: Seq<Ty>, ty: Ty, x: Ty)
        ensures #[trigger] kept.push(ty).contains(x) == (kept.contains(x) || x == ty),
    {
        assert(kept.push(ty)[kept.len() as int] == ty);
        if kept.contains(x) { assert(kept.push(ty)[kept.index_of(x)] == x); }
    }
    pub(crate) broadcast proof fn sorted(ty: Ty, excluded: Absence, kept: Seq<Ty>, present: Ty, removed: Option<Absence>)
        requires
            #[trigger] sifted(alternatives(ty), alternatives(ty).len() as int, excluded, kept, removed),
            if removed is Some { spans(kept, present) } else { present == ty },
        ensures #[trigger] splits(ty, excluded, present, removed),
    {
        broadcast use crate::form::laws::lists;
    }
}
}
