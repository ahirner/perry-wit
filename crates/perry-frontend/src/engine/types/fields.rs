use super::{Absence, Ty, TyKind, TypeTable, unions};
use perry_mir::join::Monotone;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ty {
    pub(crate) fn is_nullish_or_never(self) -> bool {
        self == Self::NEVER || self.absence().is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.absence()))]
    pub(crate) fn absence(self) -> Option<perry_mir::Absence> {
        match self {
            Self::VOID => Some(perry_mir::Absence::Undefined),
            Self::NULL => Some(perry_mir::Absence::Null),
            _ => None,
        }
    }
}

pub(crate) struct Contents {
    pub(super) reference: bool,
    pub(super) function: bool,
    pub(super) absent: Option<Absence>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(ty, out), ty != Ty::BOTTOM ==> out != Ty::BOTTOM && lacks(states, out), known(ty) ==> known(out)))]
pub(super) fn with_absences(t: &mut TypeTable, ty: Ty, states: Option<Absence>) -> Ty {
    match states {
        None => ty,
        _ if ty == Ty::BOTTOM => ty,
        Some(Absence::Undefined) => t.union(&[ty, Ty::VOID]),
        Some(Absence::Null) => t.union(&[ty, Ty::NULL]),
        Some(Absence::Both) => t.union(&[ty, Ty::VOID, Ty::NULL]),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == match self.absence() { Some(s) => if s.le(states) { Some(s) } else { None }, None => None }))]
    pub(super) fn absence_in(self, states: Absence) -> Option<Absence> {
        match self.absence() {
            Some(state) if state.is_subset_of(states) => Some(state),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures splits(ty, out.0, out.1)))]
    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures splits(ty, out.0, out.1)))]
    pub(super) fn partition_absences(
        &mut self,
        ty: Ty,
        excluded: Absence,
    ) -> (Ty, Option<Absence>) {
        let TyKind::Union(span) = self.kind(ty) else {
            return match ty.absence_in(excluded) {
                Some(state) => (Ty::NEVER, Some(state)),
                None => (ty, None),
            };
        };
        let mut removed = None;
        let mut kept = std::mem::take(&mut self.scratch);
        kept.clear();
        let members = self.ty_slice(span);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant canonical(kept@), forall |i: int, j: int| 0 <= i < kept@.len() && it.index@ <= j < items(span).len() ==> #[trigger] kept@[i] == #[trigger] items(span)[j] || before(kept@[i], items(span)[j]), forall |i: int, v: Content| 0 <= i < it.index@ && #[trigger] fits(items(span)[i], v) ==> any(kept@, v) || lacking(removed, v), carried(kept@, items(span)), known(ty) ==> named(kept@)))]
        for &member in members {
            match member.absence_in(excluded) {
                Some(state) => removed = removed.join(Some(state)),
                None => kept.push(member),
            }
        }
        let result = if removed.is_some() {
            unions::intern(self, &kept)
        } else {
            ty
        };
        self.scratch = kept;
        (result, removed)
    }
}
