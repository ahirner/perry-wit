use super::{Layout, Ty, TyKind, TypeTable, algebra};
use perry_mir::{RegexShape, join::Monotone};

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == alternatives(self.now(ty))))]
    pub(crate) fn alternatives(&self, ty: Ty) -> &[Ty] {
        let (this, form) = self.choices(ty);
        match form {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(this),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out != Ty::BOTTOM, keeps(members@, seq![out])))]
    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flatten(self, members, &mut flat);
        finish(self, flat)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match old(self).look(ty) { TyKind::Bottom | TyKind::Never | TyKind::Open => out == ty, TyKind::Layout(Layout::Array(slot)) => out == slot, TyKind::Layout(Layout::Tuple(slots)) => keeps(items(slots), seq![out]), _ => out == Ty::DYNAMIC }))]
    pub(in crate::engine) fn element(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Bottom | TyKind::Never | TyKind::Open => ty,
            TyKind::Layout(Layout::Array(element)) => element,
            TyKind::Layout(Layout::Tuple(span)) => {
                let mut flat = std::mem::take(&mut self.scratch);
                flatten(self, self.ty_slice(span), &mut flat);
                finish(self, flat)
            }
            _ => Ty::DYNAMIC,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures reads(self.look(ty), slot, out)))]
    pub(in crate::engine) fn item(&self, ty: Ty, slot: Option<Ty>) -> Item {
        match (slot, self.kind(ty)) {
            (Some(slot), _) => Item::Slot(slot),
            (None, TyKind::Bottom | TyKind::Never | TyKind::Open) => Item::Unknown,
            (
                None,
                TyKind::Native(_)
                | TyKind::Regex(_)
                | TyKind::Timer
                | TyKind::Variant(_)
                | TyKind::WitCarrier(_)
                | TyKind::Layout(Layout::Promise(..)),
            ) => Item::Builtin,
            (None, _) => Item::Boxed,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::engine) enum Item {
    Slot(Ty),
    Boxed,
    Builtin,
    Unknown,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures merges(seq![], members@, final(flat)@)))]
fn flatten(types: &TypeTable, members: &[Ty], flat: &mut Vec<Ty>) {
    flat.clear();
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant merges(seq![], members@.take(it.index@), flat@)))]
    for &member in members {
        let arms = types.alternatives(member);
        #[cfg_attr(verus_keep_ghost, verus_spec(at => invariant merges(members@.take(it.index@), arms@.take(at.index@), flat@)))]
        for &arm in arms {
            add(flat, arm);
        }
    }
}

const MAX_OBJECT_ARMS: usize = 256;

struct Merged {
    number: Ty,
    boolean: Ty,
    string: Ty,
    regex: Option<RegexShape>,
    caught: Option<Ty>,
}

impl Merged {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(), single(ty), ensures final(self).absorbs(old(self), ty, out)))]
    fn absorb(&mut self, t: &mut TypeTable, ty: Ty) -> bool {
        let group = match t.kind(ty) {
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => &mut self.number,
            TyKind::Boolean | TyKind::BooleanLiteral(_) => &mut self.boolean,
            TyKind::String | TyKind::Literal(_) => &mut self.string,
            TyKind::Regex(shape) => {
                self.regex = self.regex.join(Some(shape));
                return true;
            }
            TyKind::Caught(reason) => {
                self.caught = Some(match self.caught {
                    Some(held) => t.join_reasons(held, reason),
                    None => reason,
                });
                return true;
            }
            _ => return false,
        };
        match algebra::immediate(t, *group, ty) {
            Some(joined) => {
                *group = joined;
                true
            }
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.valid(), canonical(old(members)@), ensures canonical(final(members)@), forall |v: Content| #[trigger] held(final(members)@, v) == (held(old(members)@, v) || self.holds(v))))]
    fn restore(self, t: &mut TypeTable, members: &mut Vec<Ty>) {
        add(members, self.number);
        add(members, self.boolean);
        add(members, self.string);
        if let Some(shape) = self.regex {
            let regex = t.intern_kind(TyKind::Regex(shape));
            add(members, regex);
        }
        if let Some(reason) = self.caught {
            let caught = t.intern_kind(TyKind::Caught(reason));
            add(members, caught);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), ensures canonical(final(members)@), keeps(old(members)@, final(members)@), forall |v: Content| #[trigger] held(final(members)@, v) ==> held(old(members)@, v) || widening(v) || old(members)@.len() > MAX_OBJECT_ARMS))]
fn reduce(t: &mut TypeTable, members: &mut Vec<Ty>) {
    if matches!(members.first(), Some(&(Ty::OPEN | Ty::DYNAMIC))) {
        members.truncate(1);
        return;
    }
    let mut merged = Merged {
        number: Ty::NEVER,
        boolean: Ty::NEVER,
        string: Ty::NEVER,
        regex: None,
        caught: None,
    };
    let (mut kept, mut objects) = (0, 0);
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant reducing(old(members)@, members@, i as int, kept as int, merged), objects <= i))]
    for i in 0..members.len() {
        let ty = members[i];
        let kind = t.kind(ty);
        if merged.absorb(t, ty) {
            continue;
        }
        if let Some(peer) = t.peer(members, kept, ty) {
            t.link(peer, ty);
            continue;
        }
        if kind.refers() && t.callee(ty).is_none() {
            objects += 1;
        }
        members[kept] = ty;
        kept += 1;
    }
    members.truncate(kept);
    if objects > MAX_OBJECT_ARMS {
        members.clear();
        members.push(Ty::DYNAMIC);
        return;
    }
    merged.restore(t, members);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures out != Ty::BOTTOM, forall |v: Content| #[trigger] admits(out, v) == held(members@, v)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), !(kind_of(ty) is Union), ensures merges(old(members)@, seq![ty], final(members)@)))]
pub(super) fn add(members: &mut Vec<Ty>, ty: Ty) {
    if matches!(ty, Ty::BOTTOM | Ty::NEVER) {
        return;
    }
    if let Err(at) = members.binary_search(&ty) {
        members.insert(at, ty);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures out != Ty::BOTTOM, keeps(members@, seq![out])))]
fn finish(t: &mut TypeTable, mut members: Vec<Ty>) -> Ty {
    reduce(t, &mut members);
    let result = intern(t, &members);
    t.scratch = members;
    t.settle();
    t.canonical(result)
}
