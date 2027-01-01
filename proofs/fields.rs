use crate::{form::{Content, admits, alternatives, canonical, fits, held, lacking, within}, law::Order};
verus! {
broadcast use { crate::form::laws::lists, crate::law::order };
pub(super) open spec fn partitions(ty: Ty, excluded: Absence, rest: Ty, states: Option<Absence>) -> bool {
    &&& rest == Ty::BOTTOM ==> ty == Ty::BOTTOM
    &&& states.le(Some(excluded)) && forall |v: Content| #![trigger admits(ty, v)] #![trigger admits(rest, v)] admits(ty, v) == (admits(rest, v) || lacking(states, v))
    &&& forall |v: Content, w: Content| lacking(Some(excluded), v) && #[trigger] admits(rest, v) ==> #[trigger] admits(rest, w)
}
pub(super) open spec fn splits(all: Seq<Ty>, excluded: Absence, rest: Seq<Ty>, states: Option<Absence>) -> bool {
    &&& states.le(Some(excluded)) && forall |v: Content| #[trigger] held(all, v) == (held(rest, v) || lacking(states, v))
    &&& forall |v: Content, w: Content| lacking(Some(excluded), v) && #[trigger] held(rest, v) ==> #[trigger] held(rest, w)
}
}
