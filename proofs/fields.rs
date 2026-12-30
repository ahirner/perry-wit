use crate::{form::{Content, admits, alternatives, canonical, fits, held, lacking, within}, law::Order};
verus! {
broadcast use { crate::form::laws::lists, crate::law::order };
/// The states are the excluded ones that are there. The rest has none of them, unless it holds everything.
pub(super) open spec fn splits(all: Seq<Ty>, excluded: Absence, rest: Seq<Ty>, states: Option<Absence>) -> bool {
    &&& states.le(Some(excluded)) && forall |v: Content| #[trigger] held(all, v) == (held(rest, v) || lacking(states, v))
    &&& forall |v: Content, w: Content| lacking(Some(excluded), v) && #[trigger] held(rest, v) ==> #[trigger] held(rest, w)
}
}
