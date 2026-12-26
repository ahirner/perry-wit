use crate::{adapters::{before, form, items}, form::{Content, admits, all_known, named, plain, any, alternatives, canonical, carried, fits, holds_all, known, lacking, single, within}, law::Order};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, crate::law::dominated, crate::law::reflexive };
pub(super) open spec fn lacks(states: Option<Absence>, ty: Ty) -> bool { forall |v: Content| lacking(states, v) ==> #[trigger] admits(ty, v) }
/// What the present part does not hold is one of the absences.
pub(super) open spec fn splits(ty: Ty, present: Ty, states: Option<Absence>) -> bool {
    (forall |v: Content| admits(ty, v) ==> #[trigger] admits(present, v) || lacking(states, v)) && within(present, ty) && (known(ty) ==> known(present))
}
}
