use super::{Absence, Ty, TypeStore};

impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns !declared || self != Ty::DYNAMIC))]
    pub(in crate::engine) fn widens_array(self, declared: bool) -> bool {
        self != Self::DYNAMIC || !declared
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures input_layout(self, stored, declared, callable, out)))]
    pub(in crate::engine) fn array_input(self, stored: Ty, declared: bool, callable: bool) -> Ty {
        if !callable && self.widens_array(declared) {
            self
        } else {
            stored
        }
    }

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

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(old(t)), old(t).valid(ty), ensures introduced(old(t), final(t), out), included(final(t), ty, out), ty != Ty::BOTTOM ==> forall |v: Absent| #[trigger] accepts(states, v) ==> included(final(t), if v is Null { Ty::NULL } else { Ty::VOID }, out)))]
pub(super) fn with_absences<T: TypeStore>(t: &mut T, ty: Ty, states: Option<Absence>) -> Ty {
    match states {
        None => ty,
        _ if ty == Ty::BOTTOM => ty,
        Some(Absence::Undefined) => t.union(&[ty, Ty::VOID]),
        Some(Absence::Null) => t.union(&[ty, Ty::NULL]),
        Some(Absence::Both) => t.union(&[ty, Ty::VOID, Ty::NULL]),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires pair(old(types), initial, stored), ensures joined(old(types), final(types), initial, stored, out)))]
pub(in crate::engine) fn field_storage<T: TypeStore>(types: &mut T, initial: Ty, stored: Ty) -> Ty {
    if stored == Ty::BOTTOM || initial == stored || initial == Ty::DYNAMIC {
        return initial;
    }
    if initial == Ty::BOTTOM {
        return stored;
    }
    if types.inspect(initial).is_array() && types.inspect(stored).is_array() {
        return initial;
    }
    let current = types.contents(initial);
    let incoming = types.contents(stored);
    let layout = if current.reference {
        with_absences(types, initial, incoming.absent)
    } else {
        initial
    };
    if types.covers_alternatives(layout, stored) {
        layout
    } else if current.reference != incoming.reference || current.function || incoming.function {
        Ty::DYNAMIC
    } else {
        types.join(layout, stored)
    }
}
