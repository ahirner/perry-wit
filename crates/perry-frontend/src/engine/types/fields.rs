use super::{Absence, Ty, TyKind, TypeTable, unions};
use perry_mir::join::Monotone;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns form::<TyKind>(self) is Never || absent(self).is_some()))]
    pub(crate) fn is_nullish_or_never(self) -> bool {
        self == Self::NEVER || self.absence().is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns absent(self)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(ty, out), if ty == Ty::BOTTOM { out == ty } else { out != Ty::BOTTOM && lacks(states, out) }, known(ty) ==> known(out)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == match absent(self) { Some(s) => if s.le(states) { Some(s) } else { None }, None => None }))]
    pub(super) fn absence_in(self, states: Absence) -> Option<Absence> {
        match self.absence() {
            Some(state) if state.is_subset_of(states) => Some(state),
            _ => None,
        }
    }
}

/// Moves the members that are no excluded absence to `kept` and returns the states of the others.
#[cfg_attr(verus_keep_ghost, verus_spec(removed => requires ordered(members@), ensures sifted(members@, members@.len() as int, excluded, final(kept)@, removed)))]
fn sift(members: &[Ty], excluded: Absence, kept: &mut Vec<Ty>) -> Option<Absence> {
    let mut removed = None;
    kept.clear();
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant sifted(members@, it.index@, excluded, kept@, removed)))]
    for &member in members {
        match member.absence_in(excluded) {
            Some(state) => removed = removed.join(Some(state)),
            None => kept.push(member),
        }
    }
    removed
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures splits(ty, Absence::Both, out.0, out.1)))]
    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> ty != Ty::BOTTOM && !admits(self.now(ty), Content::Undefined)))]
    pub(crate) fn may_be_undefined(&self, ty: Ty) -> bool {
        self.may_be_absent(ty, Absence::Undefined)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> ty != Ty::BOTTOM && forall |v: Content| lacking(Some(states), v) ==> !#[trigger] admits(self.now(ty), v)))]
    pub(in crate::engine) fn may_be_absent(&self, ty: Ty, states: Absence) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int, v: Content| 0 <= i < it.index@ && lacking(Some(states), v) ==> !#[trigger] fits(alternatives(self.now(ty))[i], v), it.index@ > 0 ==> ty != Ty::BOTTOM))]
        for &member in self.alternatives(ty) {
            let hides_absence = matches!(
                self.kind(member),
                TyKind::Dynamic
                    | TyKind::Open
                    | TyKind::Bottom
                    | TyKind::Caught(_)
                    | TyKind::BoxedReason
                    | TyKind::WitCarrier(_)
            );
            if hides_absence || member.absence_in(states).is_some() {
                return true;
            }
        }
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures splits(ty, excluded, out.0, out.1)))]
    pub(super) fn partition_absences(
        &mut self,
        ty: Ty,
        excluded: Absence,
    ) -> (Ty, Option<Absence>) {
        let mut kept = std::mem::take(&mut self.scratch);
        let removed = sift(self.alternatives(ty), excluded, &mut kept);
        let present = if removed.is_some() {
            unions::intern(self, &kept)
        } else {
            ty
        };
        self.scratch = kept;
        (present, removed)
    }
}
