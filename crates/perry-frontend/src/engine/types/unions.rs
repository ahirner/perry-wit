use super::{Layout, Ty, TyKind, TypeListId, TypeTable};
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
        self.flatten_union(members, &mut flat);
        self.finish_union(flat)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures listed(old(self), ty, out)))]
    pub(crate) fn listed(&mut self, ty: Ty) -> Option<Ty> {
        if self.kind(ty).lists() {
            Some(self.element(ty))
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match old(self).look(ty) { TyKind::Bottom | TyKind::Never | TyKind::Open => out == ty, k if k.positional() => listed(old(self), ty, Some(out)), _ => out == Ty::DYNAMIC }))]
    pub(in crate::engine) fn element(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Bottom | TyKind::Never | TyKind::Open => ty,
            TyKind::Layout(Layout::Array(element)) => element,
            TyKind::Layout(Layout::Tuple(span) | Layout::Sequence(span, _)) => {
                self.slot_union(span, false)
            }
            _ => Ty::DYNAMIC,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures elements(old(self), items(span), parsed, out)))]
    pub(super) fn slot_union(&mut self, span: TypeListId, parsed: bool) -> Ty {
        let slots = self.ty_slice(span);
        // Joining two record schemas registers them for shared storage, even if the result is discarded.
        if parsed && !slots.is_empty() {
            let first = slots[0];
            if slots.iter().all(
                #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (*slot == first)))]
                |slot: &Ty| -> bool { *slot == first },
            ) {
                return first;
            }
            if !slots.iter().all(
                #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out ==> scalar(*slot)))]
                |slot: &Ty| -> bool { self.scalar_or_absent(*slot) },
            ) {
                return Ty::DYNAMIC;
            }
        }
        if slots.len() == 1 && slots[0] != Ty::BOTTOM {
            return self.canonical(slots[0]);
        }
        let mut flat = std::mem::take(&mut self.scratch);
        self.flatten_union(self.ty_slice(span), &mut flat);
        self.finish_union(flat)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match layout {
        Layout::Sequence(span, _) => out matches Layout::Array(item) && elements(old(self), items(span), parsed, item),
        _ => out == layout }))]
    pub(in crate::engine) fn storage_layout(&mut self, layout: Layout, parsed: bool) -> Layout {
        match layout {
            Layout::Sequence(span, _) => Layout::Array(self.slot_union(span, parsed)),
            _ => layout,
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

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures merges(seq![], members@, final(flat)@)))]
    fn flatten_union(&self, members: &[Ty], flat: &mut Vec<Ty>) {
        flat.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant merges(seq![], members@.take(it.index@), flat@)))]
        for &member in members {
            let arms = self.alternatives(member);
            #[cfg_attr(verus_keep_ghost, verus_spec(at => invariant merges(members@.take(it.index@), arms@.take(at.index@), flat@)))]
            for &arm in arms {
                add(flat, arm);
            }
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

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(merged).valid(), single(ty), kind == old(self).look(ty), ensures final(merged).absorbs(old(merged), ty, out)))]
    fn absorb(&mut self, merged: &mut Merged, ty: Ty, kind: TyKind) -> bool {
        let group = match kind {
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => &mut merged.number,
            TyKind::Boolean | TyKind::BooleanLiteral(_) => &mut merged.boolean,
            TyKind::String | TyKind::Literal(_) => &mut merged.string,
            TyKind::Regex(shape) => {
                merged.regex = merged.regex.join(Some(shape));
                return true;
            }
            TyKind::Caught(reason) => {
                merged.caught = Some(match merged.caught {
                    Some(held) => self.join_reasons(held, reason),
                    None => reason,
                });
                return true;
            }
            _ => return false,
        };
        match self.immediate_join(*group, ty) {
            Some(joined) => {
                *group = joined;
                true
            }
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires merged.valid(), canonical(old(members)@), ensures canonical(final(members)@), forall |v: Content| #[trigger] held(final(members)@, v) == (held(old(members)@, v) || merged.holds(v))))]
    fn restore(&mut self, merged: Merged, members: &mut Vec<Ty>) {
        add(members, merged.number);
        add(members, merged.boolean);
        add(members, merged.string);
        if let Some(shape) = merged.regex {
            let regex = self.intern_kind(TyKind::Regex(shape));
            add(members, regex);
        }
        if let Some(reason) = merged.caught {
            let caught = self.intern_kind(TyKind::Caught(reason));
            add(members, caught);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires canonical(old(members)@), ensures canonical(final(members)@), keeps(old(members)@, final(members)@), forall |v: Content| #[trigger] held(final(members)@, v) ==> held(old(members)@, v) || widening(v) || old(members)@.len() > MAX_OBJECT_ARMS))]
    fn reduce(&mut self, members: &mut Vec<Ty>) {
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
            let kind = self.kind(ty);
            if self.absorb(&mut merged, ty, kind) {
                continue;
            }
            if let Some(peer) = self.peer(members, kept, ty) {
                self.link(peer, ty);
                continue;
            }
            if kind.refers() && self.callee(ty).is_none() {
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
        self.restore(merged, members);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures out != Ty::BOTTOM, forall |v: Content| #[trigger] admits(out, v) == held(members@, v)))]
    pub(super) fn intern_union(&mut self, members: &[Ty]) -> Ty {
        match members.len() {
            0 => Ty::NEVER,
            1 => members[0],
            _ => {
                let span = self.type_list(members);
                self.intern_kind(TyKind::Union(span))
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(members@), ensures out != Ty::BOTTOM, keeps(members@, seq![out])))]
    fn finish_union(&mut self, mut members: Vec<Ty>) -> Ty {
        self.reduce(&mut members);
        let result = self.intern_union(&members);
        self.scratch = members;
        self.settle();
        self.canonical(result)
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
