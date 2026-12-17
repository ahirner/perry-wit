use super::{Absence, Form, Join, Structure, Ty};
use perry_mir::join::Monotone;
#[cfg(verus_keep_ghost)]
use {
    crate::{lattice::*, records_spec::*},
    vstd::prelude::*,
};
impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures out==(self==Ty::NEVER || self==Ty::NULL || self==Ty::VOID),
    ))]
    pub(crate) fn is_nullish_or_never(self) -> bool {
        self == Self::NEVER || self.absence().is_some()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures crate::absence::null(out)==(self==Ty::NULL),crate::absence::undefined(out)==(self==Ty::VOID),
    ))]
    pub(crate) fn absence(self) -> Option<perry_mir::Absence> {
        match self {
            Self::VOID => Some(perry_mir::Absence::Undefined),
            Self::NULL => Some(perry_mir::Absence::Null),
            _ => None,
        }
    }
}

struct Contents {
    reference: bool,
    function: bool,
    absent: Option<Absence>,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires types.valid(ty),
    ensures out.describes(types,types.arms(ty),types.arms(ty).len()),
))]
fn contents<T: Structure>(types: &T, ty: Ty) -> Contents {
    let mut flags = Contents {
        reference: false,
        function: false,
        absent: None,
    };
    let members = types.alternatives_of(&ty);
    #[cfg_attr(verus_keep_ghost,verus_spec(it=>
        invariant it.seq().unref()==members@,alternatives(types,ty,members@),
            flags.describes(types,members@,it.index@ as nat),
    ))]
    for &member in members {
        proof! {assert(member==members@[it.index@]);flags.including(types,members@,it.index@);}
        let kind = types.inspect(member);
        flags.reference |= kind.scalar().is_none()
            && !matches!(kind, Form::Void | Form::Null | Form::Never | Form::Symbol);
        flags.function |= kind.function().is_some();
        let absent = member.absence();
        let both = flags.absent.join(absent);
        proof! {crate::absence::union(flags.absent,absent,both);}
        flags.absent = both;
    }
    flags
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires canonical(old(t)),old(t).valid(ty),
    ensures extends(old(t),final(t)),final(t).valid(out),included(final(t),ty,out),
        ty!=Ty::BOTTOM && crate::absence::null(states) ==> included(final(t),Ty::NULL,out),
        ty!=Ty::BOTTOM && crate::absence::undefined(states) ==> included(final(t),Ty::VOID,out),
))]
pub(super) fn with_absences<T: Structure>(t: &mut T, ty: Ty, states: Option<Absence>) -> Ty {
    use super::unions::union;
    match states {
        None => ty,
        _ if ty == Ty::BOTTOM => ty,
        Some(Absence::Undefined) => union(t, &[ty, Ty::VOID]),
        Some(Absence::Null) => union(t, &[ty, Ty::NULL]),
        Some(Absence::Both) => union(t, &[ty, Ty::VOID, Ty::NULL]),
    }
}

pub(in crate::engine) trait Storage: Join {
    fn collection_shape(&self, a: Ty, b: Ty) -> bool;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(t),
        ensures out==references(self,self.arms(t),self.arms(t).len()),
    ))]
    fn may_reference(&self, t: Ty) -> bool {
        contents(self, t).reference
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires canonical(old(self)),old(self).valid(initial),old(self).valid(stored),
        ensures extends(old(self),final(self)),final(self).valid(out),covers_both(final(self),initial,stored,out),
    ))]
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
        let current = contents(self, initial);
        let incoming = contents(self, stored);
        let layout = if current.reference {
            with_absences(self, initial, incoming.absent)
        } else {
            initial
        };
        if super::algebra::covers(self, layout, stored) {
            layout
        } else if current.reference != incoming.reference || current.function || incoming.function {
            Ty::DYNAMIC
        } else {
            self.join(layout, stored)
        }
    }
}
