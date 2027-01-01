use super::{Absence, Ty, TyKind, TypeTable, unions};
use perry_mir::join::Monotone;

impl Ty {
    pub(crate) fn is_nullish_or_never(self) -> bool {
        self == Self::NEVER || self.absence().is_some()
    }

    pub(crate) fn absence(self) -> Option<perry_mir::Absence> {
        match self {
            Self::VOID => Some(perry_mir::Absence::Undefined),
            Self::NULL => Some(perry_mir::Absence::Null),
            _ => None,
        }
    }
}

impl TypeTable {
    pub(super) fn add_absences(&mut self, ty: Ty, states: Option<Absence>) -> Ty {
        match states {
            None => ty,
            _ if ty == Ty::BOTTOM => ty,
            Some(Absence::Undefined) => self.union(&[ty, Ty::VOID]),
            Some(Absence::Null) => self.union(&[ty, Ty::NULL]),
            Some(Absence::Both) => self.union(&[ty, Ty::VOID, Ty::NULL]),
        }
    }
}

impl Ty {
    pub(super) fn absence_in(self, states: Absence) -> Option<Absence> {
        match self.absence() {
            Some(state) if state.is_subset_of(states) => Some(state),
            _ => None,
        }
    }
}

impl TypeTable {
    /// What a read finds in a variable that no path has written before.
    pub(in crate::engine) fn unwritten(&mut self, held: Ty) -> Ty {
        if held == Ty::BOTTOM {
            Ty::VOID
        } else {
            self.add_absences(held, Some(Absence::Undefined))
        }
    }

    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    pub(in crate::engine) fn may_be_absent(&self, ty: Ty, states: Absence) -> bool {
        let members = self.alternatives(ty);
        for &member in members {
            let kind = self.kind(member);
            if kind.unnamed()
                || matches!(kind, TyKind::Bottom | TyKind::WitCarrier(_))
                || member.absence_in(states).is_some()
            {
                return true;
            }
        }
        ty == Ty::BOTTOM
    }

    pub(super) fn partition_absences(
        &mut self,
        ty: Ty,
        excluded: Absence,
    ) -> (Ty, Option<Absence>) {
        let mut kept = std::mem::take(&mut self.scratch);
        let mut removed = None;
        kept.clear();
        for &member in self.alternatives(ty) {
            match member.absence_in(excluded) {
                Some(state) => removed = removed.join(Some(state)),
                None => unions::add(&mut kept, member),
            }
        }
        let present = if removed.is_some() {
            self.intern_union(&kept)
        } else {
            ty
        };
        self.scratch = kept;
        (present, removed)
    }
}
