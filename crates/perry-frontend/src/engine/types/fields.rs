use super::{Absence, Ty, TyKind, TypeTable, unions};
use perry_mir::join::Monotone;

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

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(ty, out), (out == Ty::BOTTOM) == (ty == Ty::BOTTOM), out != Ty::BOTTOM ==> forall |v: Content| lacking(states, v) ==> #[trigger] admits(out, v)))]
pub(super) fn with_absences(t: &mut TypeTable, ty: Ty, states: Option<Absence>) -> Ty {
    match states {
        None => ty,
        _ if ty == Ty::BOTTOM => ty,
        Some(Absence::Undefined) => t.union(&[ty, Ty::VOID]),
        Some(Absence::Null) => t.union(&[ty, Ty::NULL]),
        Some(Absence::Both) => t.union(&[ty, Ty::VOID, Ty::NULL]),
    }
}

impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self.absence() { Some(s) if s.le(states) => Some(s), _ => None }))]
    pub(super) fn absence_in(self, states: Absence) -> Option<Absence> {
        match self.absence() {
            Some(state) if state.is_subset_of(states) => Some(state),
            _ => None,
        }
    }
}

impl TypeTable {
    /// What a read finds in a variable that no path has written before.
    #[cfg_attr(verus_keep_ghost, verus_spec(found => ensures within(held, found), admits(found, Content::Undefined)))]
    pub(in crate::engine) fn unwritten(&mut self, held: Ty, optional: bool) -> Ty {
        if held == Ty::BOTTOM {
            Ty::VOID
        } else if optional {
            with_absences(self, held, Some(Absence::Undefined))
        } else {
            held
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures splits(seq![ty], Absence::Both, seq![out.0], out.1)))]
    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> ty != Ty::BOTTOM && forall |v: Content| lacking(Some(states), v) ==> !#[trigger] admits(ty, v)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures splits(seq![ty], excluded, seq![out.0], out.1)))]
    pub(super) fn partition_absences(
        &mut self,
        ty: Ty,
        excluded: Absence,
    ) -> (Ty, Option<Absence>) {
        let mut kept = std::mem::take(&mut self.scratch);
        let mut removed = None;
        kept.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant canonical(kept@), splits(alternatives(self.now(ty)).take(it.index@), excluded, kept@, removed)))]
        for &member in self.alternatives(ty) {
            match member.absence_in(excluded) {
                Some(state) => removed = removed.join(Some(state)),
                None => unions::add(&mut kept, member),
            }
        }
        let present = if removed.is_some() {
            unions::intern(self, &kept)
        } else {
            ty
        };
        self.scratch = kept;
        (present, removed)
    }
}
