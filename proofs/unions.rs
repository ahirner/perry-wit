use crate::{shape::RegexShape, algebra::grouped, adapters::{before, form, items, ordered}, law::Order, form::{Content, admits, itemizes, all_known, named, plain, any, alternatives, canonical, carried, fits, held, holds_all, known, single, within}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, crate::law::dominated, crate::law::reflexive, laws::grown };
use laws::inserted;
/// The members before `i` are among the first `kept` ones or in one of the groups.
spec fn reducing(from: Seq<Ty>, now: Seq<Ty>, i: int, kept: int, number: Ty, boolean: Ty, regex: Option<RegexShape>) -> bool {
    &&& 0 <= kept <= i <= now.len() == from.len() && canonical(now.take(kept)) && grouped(number, ValueKind::Number) && grouped(boolean, ValueKind::Boolean)
    &&& forall |j: int| i <= j < now.len() ==> #[trigger] now[j] == from[j]
    &&& forall |j: int, k: int| 0 <= j < kept && i <= k < now.len() ==> #[trigger] now[j] == #[trigger] now[k] || before(now[j], now[k])
    &&& forall |j: int, v: Content| 0 <= j < i && #[trigger] fits(from[j], v) ==> any(now.take(kept), v) || fits(number, v) || fits(boolean, v) || matched(regex, v)
    &&& named(from) ==> named(now.take(kept)) && number == Ty::NEVER && boolean == Ty::NEVER && regex is None
}
spec fn matched(shape: Option<RegexShape>, v: Content) -> bool {
    shape matches Some(s) && v matches Content::Regex(global, captures) && (RegexShape { global: Some(global), captures: Some(captures) }).le(s)
}
pub(crate) mod laws {
    use super::*;
    pub(crate) open spec fn inserted(s: Seq<Ty>, z: Seq<Ty>, ty: Ty) -> bool { z == s && s.contains(ty) || exists |i: int| 0 <= i <= s.len() && z == #[trigger] s.insert(i, ty) }
    pub(crate) broadcast proof fn grown(s: Seq<Ty>, z: Seq<Ty>, ty: Ty)
        requires #[trigger] inserted(s, z, ty), canonical(s), single(ty), ordered(z),
        ensures canonical(z), carried(s, z), forall |v: Content| fits(ty, v) ==> #[trigger] any(z, v), named(s) && plain(ty) ==> named(z),
    {
        let i = if s.contains(ty) && z == s { s.index_of(ty) } else { choose |i: int| 0 <= i <= s.len() && z == #[trigger] s.insert(i, ty) };
        assert(z[i] == ty);
        if z != s { assert forall |j: int| 0 <= j < s.len() implies #[trigger] s[j] == z[if j < i { j } else { j + 1 }] by {} }
    }
}
}
