use super::{Absence, Ty, TypeTable};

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

pub(crate) struct Contents {
    pub(super) reference: bool,
    pub(super) function: bool,
    pub(super) absent: Option<Absence>,
}

pub(super) fn with_absences(t: &mut TypeTable, ty: Ty, states: Option<Absence>) -> Ty {
    match states {
        None => ty,
        _ if ty == Ty::BOTTOM => ty,
        Some(Absence::Undefined) => t.union(&[ty, Ty::VOID]),
        Some(Absence::Null) => t.union(&[ty, Ty::NULL]),
        Some(Absence::Both) => t.union(&[ty, Ty::VOID, Ty::NULL]),
    }
}
