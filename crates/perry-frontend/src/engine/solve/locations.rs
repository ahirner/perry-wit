use super::{BitSet, Fact, Facts, LocId, Ty, TypeTable, Value};
use crate::engine::types::{Idx, IdxVec};
#[cfg(not(verus_keep_ghost))]
use {super::Provenance, crate::engine::types::LocationSpan};

/// What every storage location holds. Only this module changes the type of a location.
#[derive(Default)]
pub(super) struct Locations {
    rows: IdxVec<LocId, Value>,
    parents: IdxVec<LocId, LocId>,
    /// The locations that hold the layout of an object. The others hold the type of its items.
    pub(super) objects: BitSet,
    /// The declared type of an object, or of the items of a list. Only its slots check a dynamic
    /// value. A location without an annotation has an open type.
    declared: IdxVec<LocId, Ty>,
    /// What dynamic locations hold in another form. The solver boxes these types.
    pub(super) outgrown: Vec<Ty>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Locations {
    #[cfg_attr(verus_keep_ghost, verus_spec(root => requires old(self).valid(loc), ensures final(self).keeps(old(self)), final(self).leads(loc, root), final(self).reads(old(self))))]
    pub(super) fn root(&mut self, loc: LocId) -> LocId {
        let mut root = loc;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.valid(root), self.valid(loc), self.rep(root) == self.rep(loc), self.rows == old(self).rows, self.parents@.len() == old(self).parents@.len(), forall |i: nat| i < old(self).parents@.len() ==> #[trigger] end(self.parents@, i) == end(old(self).parents@, i), decreases root.at()))]
        while self.parents[root] != root {
            let next = self.parents[self.parents[root]];
            self.parents[root] = next;
            root = next;
        }
        root
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).leads(root, root), old(self).leads(alias, alias), root.at() < alias.at(), ensures final(self).linked(old(self), alias, root)))]
    fn link(&mut self, alias: LocId, root: LocId) {
        self.parents[alias] = root;
        if self.declared[root] == Ty::OPEN {
            self.declared[root] = self.declared[alias];
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).leads(root, root), within(old(self).ty(root), ty), ensures final(self).keeps(old(self)), final(self).leads(root, root), final(self).ty(root) == ty, final(self).stores(old(self), root, ty)))]
    fn replace(&mut self, root: LocId, ty: Ty) -> bool {
        let before = self.rows[root].ty;
        if ty == Ty::DYNAMIC {
            self.outgrow(before);
        }
        self.rows[root].ty = ty;
        before != ty
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).keeps(old(self)), final(self).boxes(ty), final(self).rows == old(self).rows, final(self).parents == old(self).parents, final(self).objects == old(self).objects, final(self).declared == old(self).declared, forall |held: Ty| #[trigger] boxed(old(self).outgrown@, held) ==> final(self).boxes(held)))]
    fn outgrow(&mut self, ty: Ty) {
        if ty != Ty::DYNAMIC {
            self.outgrown.push(ty);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).leads(root, root), old(self).whole(root), itemizes(old(self).ty(root), items), ensures final(self).keeps(old(self)), final(self).follows(old(self)), !final(self).whole(root)))]
    fn itemize(&mut self, root: LocId, items: Ty) {
        self.objects.remove(root.index());
        self.rows[root].ty = items;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Facts {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values), final(self).values.stores(&old(self).values, loc, value)))]
    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) {
        let root = self.values.root(loc);
        if self.join(types, root, value) {
            self.mark(Fact::Storage(root));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).values.leads(root, root), ensures final(self).values.keeps(&old(self).values), final(self).values.stores(&old(self).values, root, value)))]
    pub(super) fn join(&mut self, types: &mut TypeTable, root: LocId, value: Ty) -> bool {
        let current = self.values.rows[root].ty;
        let next = if self.values.objects.contains(root.index()) {
            types.join_layout(current, value)
        } else {
            types.join_bounded(current, value)
        };
        self.values.replace(root, next);
        let merged = self.join_layouts(types, next);
        let root = self.values.root(root);
        if self.values.rows[root].ty == next {
            self.values.replace(root, merged);
        }
        if self.values.rows[root].ty == Ty::DYNAMIC {
            self.values.outgrow(value);
        }
        self.values.rows[root].ty != current
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values), forall |v: Content| #[trigger] admits(layout, v) ==> final(self).values.describes(loc, v)))]
    pub(super) fn write_object(&mut self, types: &mut TypeTable, loc: LocId, layout: Ty) {
        let root = self.values.root(loc);
        let stored = if self.values.objects.contains(root.index()) {
            layout
        } else {
            types.element(layout)
        };
        self.write(types, root, stored);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values), final(self).values.follows(&old(self).values), !final(self).values.whole(loc)))]
    pub(super) fn store_list(&mut self, types: &mut TypeTable, loc: LocId) {
        let root = self.values.root(loc);
        if self.values.objects.contains(root.index()) {
            let items = types.element(self.values.rows[root].ty);
            self.values.itemize(root, items);
            self.mark(Fact::Storage(root));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values), final(self).values.annotation(loc) == if old(self).values.annotation(loc) == Ty::OPEN { ty } else { old(self).values.annotation(loc) }))]
    pub(super) fn annotate(&mut self, loc: LocId, ty: Ty) {
        let root = self.values.root(loc);
        if self.values.declared[root] == Ty::OPEN {
            self.values.declared[root] = ty;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values), out == final(self).values.annotation(loc)))]
    pub(super) fn annotation(&mut self, loc: LocId) -> Ty {
        let root = self.values.root(loc);
        self.values.declared[root]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values)))]
    pub(super) fn settle(&mut self, loc: LocId, value: Ty) -> bool {
        let root = self.values.root(loc);
        if self.values.rows[root].ty != Ty::BOTTOM {
            return false;
        }
        self.set(root, value);
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.leads(root, root), within(old(self).values.ty(root), value), ensures final(self).values.keeps(&old(self).values), final(self).values.stores(&old(self).values, root, value)))]
    pub(super) fn set(&mut self, root: LocId, value: Ty) {
        if self.values.replace(root, value) {
            self.mark(Fact::Storage(root));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(left), old(self).values.valid(right), ensures final(self).values.keeps(&old(self).values)))]
    pub(super) fn merge_layouts(&mut self, types: &mut TypeTable, left: LocId, right: LocId) {
        let left = self.values.root(left);
        let right = self.values.root(right);
        if left == right {
            return;
        }
        let (root, alias) = if left.index() < right.index() {
            (left, right)
        } else {
            (right, left)
        };
        #[cfg(not(verus_keep_ghost))]
        for loc in [root, alias] {
            debug_assert_eq!(self.values[loc].origin, Provenance::Pending);
        }
        if self.values.objects.contains(root.index()) != self.values.objects.contains(alias.index())
        {
            self.store_list(types, root);
            self.store_list(types, alias);
        }
        let held = self.values.rows[alias].ty;
        let merged = if self.nests(types, root, alias) {
            self.values.outgrow(held);
            Ty::DYNAMIC
        } else {
            held
        };
        self.values.link(alias, root);
        // Readers of the retired location must resubscribe even when its type matched.
        self.mark(Fact::Storage(alias));
        self.mark(Fact::Storage(root));
        self.write(types, root, merged);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Locations {
    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn push(&mut self, initial: Ty) -> LocId {
        let loc = self.rows.push(Value::pending(initial));
        self.parents.push(loc);
        self.declared.push(Ty::OPEN);
        loc
    }

    pub(super) fn append(&mut self, initial: impl ExactSizeIterator<Item = Ty>) -> LocationSpan {
        let span = self.rows.append_locations(initial.map(Value::pending));
        for loc in span.locations() {
            self.parents.push(loc);
            self.declared.push(Ty::OPEN);
        }
        span
    }

    pub(super) fn trace(&mut self, loc: LocId, origin: Provenance) {
        self.rows[loc].origin = origin;
    }

    pub(super) fn resolve(&self, mut loc: LocId) -> (LocId, Ty) {
        while self.parents[loc] != loc {
            loc = self.parents[loc];
        }
        (loc, self.rows[loc].ty)
    }

    pub(super) fn ids(&self) -> impl DoubleEndedIterator<Item = LocId> + use<> {
        self.rows.ids()
    }

    pub(super) fn types(&self) -> IdxVec<LocId, Ty> {
        let mut types = self.rows.map(|value| value.ty);
        for loc in self.ids() {
            types[loc] = self.resolve(loc).1;
        }
        types
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::ops::Index<LocId> for Locations {
    type Output = Value;

    fn index(&self, loc: LocId) -> &Value {
        &self.rows[loc]
    }
}
