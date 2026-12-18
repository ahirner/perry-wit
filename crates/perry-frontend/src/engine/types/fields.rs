use super::{Absence, Join, Structure, Ty};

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

pub(in crate::engine) struct Contents {
    pub(super) reference: bool,
    pub(super) function: bool,
    pub(super) absent: Option<Absence>,
}

pub(super) fn with_absences<T: Structure>(t: &mut T, ty: Ty, states: Option<Absence>) -> Ty {
    match states {
        None => ty,
        _ if ty == Ty::BOTTOM => ty,
        Some(Absence::Undefined) => t.union(&[ty, Ty::VOID]),
        Some(Absence::Null) => t.union(&[ty, Ty::NULL]),
        Some(Absence::Both) => t.union(&[ty, Ty::VOID, Ty::NULL]),
    }
}

pub(in crate::engine) trait Storage: Join {
    fn covers(&self, wide: Ty, narrow: Ty) -> bool;

    fn collection_shape(&self, a: Ty, b: Ty) -> bool;
    fn contents(&self, t: Ty) -> Contents;

    fn may_reference(&self, t: Ty) -> bool {
        self.contents(t).reference
    }

    fn field_storage(&mut self, initial: Ty, stored: Ty) -> Ty {
        if stored == Ty::BOTTOM || initial == stored || initial == Ty::DYNAMIC {
            return initial;
        }
        if initial == Ty::BOTTOM {
            return stored;
        }
        if self.inspect(initial).is_array() && self.inspect(stored).is_array() {
            return initial;
        }
        let current = self.contents(initial);
        let incoming = self.contents(stored);
        let layout = if current.reference {
            with_absences(self, initial, incoming.absent)
        } else {
            initial
        };
        if self.covers(layout, stored) {
            layout
        } else if current.reference != incoming.reference || current.function || incoming.function {
            Ty::DYNAMIC
        } else {
            self.join(layout, stored)
        }
    }
}
