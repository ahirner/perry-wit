use super::{Form, Ty, TyKind, TypeTable, algebra};
use perry_mir::{ValueKind, join::Monotone};

pub(super) fn flatten(types: &TypeTable, out: &mut Vec<Ty>, members: &[Ty]) {
    out.clear();
    for member in members {
        for &ty in types.alternatives(member) {
            add(out, ty);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Absent,
    Value,
    Cell,
    Promise,
}

fn reduce(t: &mut TypeTable, members: &mut Vec<Ty>) -> Ty {
    if let Some(&top @ (Ty::OPEN | Ty::DYNAMIC)) = members.first() {
        return top;
    }
    let mut family = Family::Absent;
    let (mut number, mut boolean, mut regex) = (Ty::NEVER, Ty::NEVER, None);
    let mut kept = 0;
    for i in 0..members.len() {
        let ty = members[i];
        let kind = t.kind(ty);
        family = match (family, kind.is_promise()) {
            _ if ty.absence().is_some() => family,
            (Family::Value, true) | (Family::Cell | Family::Promise, false) => return Ty::DYNAMIC,
            (_, false) => Family::Value,
            (Family::Promise, true) if matches!(kind, Form::Promise(..)) => return Ty::DYNAMIC,
            (Family::Promise, true) => family,
            _ if matches!(kind, Form::Promise(..)) => Family::Promise,
            _ => Family::Cell,
        };
        if let Form::Regex(shape) = kind {
            regex = regex.join(Some(shape));
            continue;
        }
        let group = match kind.scalar() {
            Some(ValueKind::Number) => Some(&mut number),
            Some(ValueKind::Boolean) => Some(&mut boolean),
            _ => None,
        };
        if let Some(group) = group
            && let Some(joined) = algebra::immediate(t, *group, ty)
        {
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
        add(members, t.regex(shape));
    }
    intern(t, members)
}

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

pub(super) fn insert_type(members: &mut Vec<Ty>, ty: Ty) {
    if let Err(i) = members.binary_search(&ty) {
        members.insert(i, ty);
    }
}

fn add(members: &mut Vec<Ty>, ty: Ty) {
    if !matches!(ty, Ty::BOTTOM | Ty::NEVER) {
        insert_type(members, ty);
    }
}

pub(super) fn finish(t: &mut TypeTable, mut members: Vec<Ty>) -> Ty {
    let result = reduce(t, &mut members);
    t.scratch = members;
    result
}
