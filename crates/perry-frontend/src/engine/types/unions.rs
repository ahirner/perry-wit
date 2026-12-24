use super::{Ty, TyKind, TypeListId, TypeTable, algebra};
use perry_mir::{ValueKind, join::Monotone};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == alternatives(*ty)))]
    pub(crate) fn alternatives<'t>(&'t self, ty: &'t Ty) -> &'t [Ty] {
        match self.kind(*ty) {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(ty),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out != Ty::BOTTOM, holds_all(members@, out), all_known(members@) ==> known(out)))]
    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant canonical(flat@), forall |i: int| 0 <= i < it.index@ ==> carried(alternatives(#[trigger] members@[i]), flat@), all_known(members@) ==> named(flat@)))]
        for &member in members {
            extend(self, &mut flat, member);
        }
        finish(self, flat)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out != Ty::BOTTOM, holds_all(items(span), out)))]
    pub(crate) fn union_span(&mut self, span: TypeListId) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        let members = self.ty_slice(span);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant canonical(flat@), forall |i: int| 0 <= i < it.index@ ==> carried(alternatives(#[trigger] items(span)[i]), flat@)))]
        for &member in members {
            extend(self, &mut flat, member);
        }
        finish(self, flat)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match form::<TyKind>(ty) { TyKind::Array(e) => out == e, TyKind::Tuple(l) => holds_all(items(l), out), _ => true }))]
    pub(super) fn element(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Array(element) => element,
            TyKind::Tuple(span) => self.union_span(span),
            _ => Ty::NEVER,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), ensures canonical(final(members)@), carried(old(members)@, final(members)@), carried(alternatives(ty), final(members)@), named(old(members)@) && known(ty) ==> named(final(members)@)))]
pub(super) fn extend(types: &TypeTable, members: &mut Vec<Ty>, ty: Ty) {
    let arms = types.alternatives(&ty);
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant canonical(members@), carried(old(members)@, members@), forall |i: int, v: Content| 0 <= i < it.index@ && #[trigger] fits(alternatives(ty)[i], v) ==> any(members@, v), named(old(members)@) && known(ty) ==> named(members@)))]
    for &arm in arms {
        add(members, arm);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Absent,
    Value,
    Cell,
    Promise,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(old(members)@), ensures out != Ty::BOTTOM, held(old(members)@, out), named(old(members)@) ==> known(out)))]
fn reduce(t: &mut TypeTable, members: &mut Vec<Ty>) -> Ty {
    if let Some(&top @ (Ty::OPEN | Ty::DYNAMIC)) = members.first() {
        return top;
    }
    let mut family = Family::Absent;
    let (mut number, mut boolean, mut regex) = (Ty::NEVER, Ty::NEVER, None);
    let mut kept = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant reducing(old(members)@, members@, i as int, kept as int, number, boolean, regex), named(old(members)@) ==> family is Absent || family is Value))]
    for i in 0..members.len() {
        let ty = members[i];
        let kind = t.kind(ty);
        family = match (family, kind.is_promise()) {
            _ if ty.absence().is_some() => family,
            (Family::Value, true) | (Family::Cell | Family::Promise, false) => return Ty::DYNAMIC,
            (_, false) => Family::Value,
            (Family::Promise, true) if matches!(kind, TyKind::Promise(..)) => return Ty::DYNAMIC,
            (Family::Promise, true) => family,
            _ if matches!(kind, TyKind::Promise(..)) => Family::Promise,
            _ => Family::Cell,
        };
        if let TyKind::Regex(shape) = kind {
            regex = regex.join(Some(shape));
            continue;
        }
        let group = match kind.scalar() {
            Some(ValueKind::Number) => Some(&mut number),
            Some(ValueKind::Boolean) => Some(&mut boolean),
            _ => None,
        };
        let joined = match &group {
            Some(group) => algebra::immediate(t, **group, ty),
            None => None,
        };
        if let (Some(group), Some(joined)) = (group, joined) {
            *group = joined;
        } else {
            members[kept] = ty;
            kept += 1;
        }
    }
    members.truncate(kept);
    add(members, number);
    add(members, boolean);
    if let Some(shape) = regex {
        let regex = t.intern_kind(TyKind::Regex(shape));
        add(members, regex);
    }
    intern(t, members)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures out != Ty::BOTTOM, held(members@, out), named(members@) ==> known(out)))]
pub(super) fn intern(t: &mut TypeTable, members: &[Ty]) -> Ty {
    match members.len() {
        0 => Ty::NEVER,
        1 => members[0],
        _ => {
            let span = t.type_list(members);
            t.intern_kind(TyKind::Union(span))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires ordered(old(members)@), ensures ordered(final(members)@), inserted(old(members)@, final(members)@, ty)))]
pub(super) fn insert_type(members: &mut Vec<Ty>, ty: Ty) {
    if let Err(i) = members.binary_search(&ty) {
        members.insert(i, ty);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), single(ty) || ty == Ty::BOTTOM || ty == Ty::NEVER, ensures canonical(final(members)@), carried(old(members)@, final(members)@), forall |v: Content| fits(ty, v) ==> #[trigger] any(final(members)@, v), named(old(members)@) && plain(ty) ==> named(final(members)@)))]
fn add(members: &mut Vec<Ty>, ty: Ty) {
    if !matches!(ty, Ty::BOTTOM | Ty::NEVER) {
        insert_type(members, ty);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures out != Ty::BOTTOM, held(members@, out), named(members@) ==> known(out)))]
pub(super) fn finish(t: &mut TypeTable, mut members: Vec<Ty>) -> Ty {
    let result = reduce(t, &mut members);
    t.scratch = members;
    result
}
