use super::{Fact, Facts, LocId, Ty, TypeTable, Value};
use crate::engine::types::{Idx, IdxVec};
#[cfg(not(verus_keep_ghost))]
use {super::Provenance, crate::engine::types::LocationSpan};

/// What every storage location holds. Only this module changes the type of a location.
#[derive(Default)]
pub(super) struct Locations {
    rows: IdxVec<LocId, Value>,
    parents: IdxVec<LocId, LocId>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Locations {
    #[cfg_attr(verus_keep_ghost, verus_spec(root => requires old(self).valid(loc), ensures final(self).keeps(old(self)), final(self).leads(loc, root), final(self).reads(old(self))))]
    pub(super) fn root(&mut self, loc: LocId) -> LocId {
        let mut root = loc;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.valid(root), self.valid(loc), self.rep(root) == self.rep(loc), self.rows == old(self).rows, self.parents@.len() == old(self).parents@.len(), forall |i: LocId| old(self).valid(i) ==> #[trigger] self.rep(i) == old(self).rep(i), decreases root.at()))]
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
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).leads(root, root), within(old(self).ty(root), ty), ensures final(self).keeps(old(self)), final(self).leads(root, root), final(self).ty(root) == ty))]
    fn replace(&mut self, root: LocId, ty: Ty) -> bool {
        let changed = self.rows[root].ty != ty;
        self.rows[root].ty = ty;
        changed
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Facts {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(loc), ensures old(types).grows(final(types)), final(self).values.keeps(&old(self).values), within(value, final(self).values.ty(loc))))]
    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) {
        let root = self.values.root(loc);
        if self.join(types, root, value) {
            self.mark(Fact::Storage(root));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).values.leads(root, root), ensures old(types).grows(final(types)), final(self).values.keeps(&old(self).values), within(value, final(self).values.ty(root))))]
    pub(super) fn join(&mut self, types: &mut TypeTable, root: LocId, value: Ty) -> bool {
        if self.declared.contains(root.index()) {
            return false;
        }
        let (next, nested) = types.join_bounded(self.values.rows[root].ty, value);
        if nested {
            self.self_nested.insert(root.index());
        }
        let next = self.join_layouts(types, next);
        self.values.replace(root, next)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values)))]
    pub(super) fn settle(&mut self, loc: LocId, value: Ty) -> bool {
        let root = self.values.root(loc);
        if self.values.rows[root].ty != Ty::BOTTOM || self.declared.contains(root.index()) {
            return false;
        }
        self.set(root, value);
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(loc), ensures final(self).values.keeps(&old(self).values)))]
    pub(super) fn declare(&mut self, loc: LocId, value: Ty) {
        let root = self.values.root(loc);
        self.set(root, value);
        self.declared.insert(root.index());
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.leads(root, root), ensures final(self).values.keeps(&old(self).values), final(self).values.ty(root) == value))]
    pub(super) fn set(&mut self, root: LocId, value: Ty) {
        if self.values.replace(root, value) {
            self.mark(Fact::Storage(root));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).values.valid(left), old(self).values.valid(right), ensures old(types).grows(final(types)), final(self).values.keeps(&old(self).values)))]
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
        let merged = self.values.rows[alias].ty;
        let self_nested = self.nests(types, root, alias);
        self.values.link(alias, root);
        // Readers of the retired location must resubscribe even when its type matched.
        self.mark(Fact::Storage(alias));
        self.mark(Fact::Storage(root));
        if self_nested {
            self.self_nested.insert(root.index());
            self.set(root, Ty::OPEN);
        } else {
            self.write(types, root, merged);
        }
        if self.self_nested.contains(alias.index()) {
            self.self_nested.insert(root.index());
        }
        if self.declared_arrays.contains(alias.index()) {
            self.declared_arrays.insert(root.index());
        }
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
        loc
    }

    pub(super) fn append(&mut self, initial: impl ExactSizeIterator<Item = Ty>) -> LocationSpan {
        let span = self.rows.append_locations(initial.map(Value::pending));
        for loc in span.locations() {
            self.parents.push(loc);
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
