use super::{Layout, Ty, TyKind, TypeListId, TypeTable, algebra};
use perry_mir::{RegexShape, ValueKind, join::Monotone};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == alternatives(self.now(ty))))]
    pub(crate) fn alternatives(&self, ty: Ty) -> &[Ty] {
        let (this, form) = self.choices(ty);
        match form {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(this),
        }
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out != Ty::BOTTOM, holds_all(members@, out), gathers(members@, out), all_known(members@) ==> known(out), final(self).extends(old(self))))]
    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant flattens(members@, it.index@ as int, flat@)))]
        for &member in members {
            extend(self, &mut flat, member);
        }
        finish(self, flat)
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out != Ty::BOTTOM, holds_all(items(span), out), gathers(items(span), out)))]
    pub(crate) fn union_span(&mut self, span: TypeListId) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        let members = self.ty_slice(span);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant flattens(items(span), it.index@ as int, flat@)))]
        for &member in members {
            extend(self, &mut flat, member);
        }
        finish(self, flat)
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match old(self).look(ty) { TyKind::Bottom | TyKind::Never | TyKind::Open => out == ty, TyKind::Layout(Layout::Array(slot)) => out == slot, TyKind::Layout(Layout::Tuple(slots)) => holds_all(items(slots), out) && gathers(items(slots), out), _ => out == Ty::DYNAMIC }))]
    pub(in crate::engine) fn element(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Bottom | TyKind::Never | TyKind::Open => ty,
            TyKind::Layout(Layout::Array(element)) => element,
            TyKind::Layout(Layout::Tuple(span)) => self.union_span(span),
            _ => Ty::DYNAMIC,
        }
    }

    /// Where an index into `ty` finds its item, given the slot that its layout has for items.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures reads(self, ty, slot, out)))]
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

/// How an item is read and written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::engine) enum Item {
    Slot(Ty),
    /// Only the boxed form of the object can find the item.
    Boxed,
    /// The compiler links a built-in member only for a constant key.
    Builtin,
    Unknown,
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), ensures canonical(final(members)@), forall |v: Content| #[trigger] any(final(members)@, v) == (any(old(members)@, v) || admits(ty, v)), named(old(members)@) && known(ty) ==> named(final(members)@)))]
pub(super) fn extend(types: &TypeTable, members: &mut Vec<Ty>, ty: Ty) {
    let arms = types.alternatives(ty);
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant canonical(members@), carried(old(members)@, members@), forall |i: int, v: Content| 0 <= i < it.index@ && #[trigger] fits(arms@[i], v) ==> any(members@, v), forall |v: Content| #[trigger] any(members@, v) ==> any(old(members)@, v) || exists |i: int| 0 <= i < it.index@ && fits(#[trigger] arms@[i], v), named(old(members)@) && known(ty) ==> named(members@)))]
    for &arm in arms {
        add(members, arm);
    }
}

const MAX_OBJECT_ARMS: usize = 256;

/// The members of which a union has one for each kind.
struct Merged {
    number: Ty,
    boolean: Ty,
    string: Ty,
    regex: Option<RegexShape>,
    caught: Option<Ty>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Merged {
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(), single(ty), ensures final(self).valid(), final(self).adds(old(self), ty, out), final(t).extends(old(t))))]
    fn absorb(&mut self, t: &mut TypeTable, ty: Ty) -> bool {
        let kind = t.kind(ty);
        let group = match kind.scalar() {
            Some(ValueKind::Number) => &mut self.number,
            Some(ValueKind::Boolean) => &mut self.boolean,
            Some(ValueKind::String) => &mut self.string,
            _ => {
                match kind {
                    TyKind::Regex(shape) => self.regex = self.regex.join(Some(shape)),
                    TyKind::Caught(reason) => {
                        self.caught = Some(match self.caught {
                            Some(held) => t.join_reasons(held, reason),
                            None => reason,
                        });
                    }
                    _ => return false,
                }
                return true;
            }
        };
        match algebra::immediate(t, *group, ty) {
            Some(joined) => {
                *group = joined;
                true
            }
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.valid(), canonical(old(members)@), ensures canonical(final(members)@), forall |v: Content| #[trigger] any(final(members)@, v) == (any(old(members)@, v) || self.holds(v)), self.empty() && named(old(members)@) ==> named(final(members)@), final(t).objects == old(t).objects))]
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

#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(old(members)@), ensures merges(old(members)@, final(members)@, out), final(t).extends(old(t))))]
fn reduce(t: &mut TypeTable, members: &mut Vec<Ty>) -> Option<Ty> {
    if let Some(&top @ (Ty::OPEN | Ty::DYNAMIC)) = members.first() {
        return Some(top);
    }
    let mut merged = Merged {
        number: Ty::NEVER,
        boolean: Ty::NEVER,
        string: Ty::NEVER,
        regex: None,
        caught: None,
    };
    let (mut promises, mut values, mut objects) = (false, false, 0);
    let mut kept = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant reducing(old(members)@, members@, i as int, kept as int, merged), named(old(members)@) ==> !promises && objects == 0, objects <= i, t.extends(old(t))))]
    for i in 0..members.len() {
        let ty = members[i];
        let kind = t.kind(ty);
        if ty.absence().is_none() {
            promises |= kind.is_promise();
            values |= !kind.is_promise();
        }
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
    if promises && values || objects > MAX_OBJECT_ARMS {
        return Some(Ty::DYNAMIC);
    }
    merged.restore(t, members);
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures spans(members@, out), final(t).objects == old(t).objects))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), single(ty) || ty == Ty::BOTTOM || ty == Ty::NEVER, ensures canonical(final(members)@), forall |v: Content| #[trigger] any(final(members)@, v) == (any(old(members)@, v) || fits(ty, v)), named(old(members)@) && plain(ty) ==> named(final(members)@)))]
fn add(members: &mut Vec<Ty>, ty: Ty) {
    if !matches!(ty, Ty::BOTTOM | Ty::NEVER) {
        insert_type(members, ty);
    }
}

#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures reduces(members@, out), final(t).extends(old(t))))]
pub(super) fn finish(t: &mut TypeTable, mut members: Vec<Ty>) -> Ty {
    let result = match reduce(t, &mut members) {
        Some(whole) => whole,
        None => intern(t, &members),
    };
    t.scratch = members;
    t.settle();
    t.canonical(result)
}
