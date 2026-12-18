use super::{Form, Ty, TyKind, TypeTable, algebra};
use perry_mir::{RegexShape, join::Monotone};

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

impl Family {
    fn extend(self, t: &TypeTable, ty: Ty) -> Option<(Self, TyKind)> {
        let kind = t.kind(ty);
        let family = match (self, kind.is_promise()) {
            _ if ty.absence().is_some() => self,
            (Self::Value, true) | (Self::Cell | Self::Promise, false) => return None,
            (_, false) => Self::Value,
            (Self::Promise, true) if matches!(kind, Form::Promise(..)) => return None,
            (Self::Promise, true) => self,
            _ if matches!(kind, Form::Promise(..)) => Self::Promise,
            _ => Self::Cell,
        };
        Some((family, kind))
    }
}

#[derive(Clone, Copy)]
struct Scalars {
    number: Ty,
    boolean: Ty,
    regex: Option<RegexShape>,
}

impl Scalars {
    fn grouped(self, t: &TypeTable, ty: Ty, kind: TyKind) -> Option<Self> {
        match kind {
            Form::Int32 | Form::Number | Form::NumberLiteral(_) => {
                let number = algebra::immediate(t, self.number, ty)?;
                Some(Self { number, ..self })
            }
            Form::Boolean | Form::BooleanLiteral(_) => Some(Self {
                boolean: algebra::immediate(t, self.boolean, ty)?,
                ..self
            }),
            Form::Regex(shape) => {
                let regex = self.regex.join(Some(shape));
                Some(Self { regex, ..self })
            }
            _ => None,
        }
    }
}

enum Reduction {
    Top(Ty),
    Grouped(Scalars),
}

fn reduce(t: &TypeTable, members: &mut Vec<Ty>) -> Reduction {
    if let Some(&top @ (Ty::OPEN | Ty::DYNAMIC)) = members.first() {
        return Reduction::Top(top);
    }
    let mut family = Family::Absent;
    let mut scalars = Scalars {
        number: Ty::NEVER,
        boolean: Ty::NEVER,
        regex: None,
    };
    let mut kept = 0;
    for i in 0..members.len() {
        let ty = members[i];
        let Some((next, kind)) = family.extend(t, ty) else {
            return Reduction::Top(Ty::DYNAMIC);
        };
        family = next;
        let grouped = scalars.grouped(t, ty, kind);
        if let Some(joined) = grouped {
            scalars = joined;
        } else {
            if i != kept {
                members[kept] = ty;
            }
            kept += 1;
        }
    }
    members.truncate(kept);
    Reduction::Grouped(scalars)
}

pub(super) fn intern(t: &mut TypeTable, members: &[Ty]) -> Ty {
    match members.len() {
        0 => Ty::NEVER,
        1 => members[0],
        _ => {
            let span = t.members.intern(members);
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
    let result = match reduce(t, &mut members) {
        Reduction::Top(ty) => ty,
        Reduction::Grouped(s) => {
            add(&mut members, s.number);
            add(&mut members, s.boolean);
            if let Some(shape) = s.regex {
                let pattern = t.regex(shape);
                add(&mut members, pattern);
            }
            intern(t, &members)
        }
    };
    t.scratch = members;
    result
}
