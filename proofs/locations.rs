verus! {
use crate::{adapters::Storage, form::{Content, admits, all_within, itemizes, parts, within}};
broadcast use { crate::form::laws::lists, links::bounded, links::halved, links::merged, boxes::added, boxes::narrowed, model::united };

use links::{descending, end};
use boxes::boxed;
mod links {
    use crate::adapters::{Idx, LocId};
    use vstd::prelude::*;
    pub(super) open spec fn end(parents: Seq<LocId>, i: nat) -> nat decreases i {
        if i < parents.len() && parents[i as int].at() < i { end(parents, parents[i as int].at() as nat) } else { i }
    }
    pub(super) open spec fn descending(parents: Seq<LocId>) -> bool { forall |i: int| 0 <= i < parents.len() ==> (#[trigger] parents[i]).at() <= i }
    pub(super) broadcast proof fn halved(p: Seq<LocId>, i: int, to: LocId, j: nat)
        requires descending(p), 0 <= i < p.len(), p[i].at() < i, to == p[p[i].at() as int], j < p.len(),
        ensures #[trigger] end(p.update(i, to), j) == end(p, j), end(p, to.at() as nat) == end(p, i as nat),
        decreases j,
    {
        assert(end(p, p[i].at() as nat) == end(p, to.at() as nat));
        if j == i { halved(p, i, to, to.at() as nat); } else if p[j as int].at() < j { halved(p, i, to, p[j as int].at() as nat); }
    }
    pub(super) broadcast proof fn bounded(p: Seq<LocId>, i: nat) ensures #[trigger] end(p, i) <= i decreases i { if i < p.len() && p[i as int].at() < i { bounded(p, p[i as int].at() as nat); } }
    pub(super) broadcast proof fn merged(p: Seq<LocId>, i: int, to: LocId, j: nat)
        requires descending(p), 0 <= i < p.len(), to.at() < i, end(p, i as nat) == i, end(p, to.at() as nat) == to.at(), j < p.len(),
        ensures #[trigger] end(p.update(i, to), j) == if end(p, j) == i { to.at() as nat } else { end(p, j) },
        decreases j,
    {
        if p[i].at() < i { bounded(p, p[i].at() as nat); }
        if p[to.at() as int].at() < to.at() { bounded(p, p[to.at() as int].at() as nat); }
        if j != i && p[j as int].at() < j { merged(p, i, to, p[j as int].at() as nat); }
        if j == i { assert(end(p.update(i, to), to.at() as nat) == to.at()); }
    }
}

mod boxes {
    use crate::{adapters::Ty, form::within};
    use vstd::prelude::*;
    /// A value of the type is boxed if the list has a type that holds it.
    pub(super) open spec fn boxed(list: Seq<Ty>, ty: Ty) -> bool { ty == Ty::DYNAMIC || exists |i: int| 0 <= i < list.len() && #[trigger] list[i] != Ty::DYNAMIC && within(ty, list[i]) }
    pub(super) broadcast proof fn added(list: Seq<Ty>, new: Ty, ty: Ty)
        ensures #![trigger boxed(list.push(new), ty)] boxed(list, ty) ==> boxed(list.push(new), ty), boxed(list.push(new), new),
    {
        assert(list.push(new)[list.len() as int] == new);
        if boxed(list, ty) && ty != Ty::DYNAMIC { let i = choose |i: int| 0 <= i < list.len() && #[trigger] list[i] != Ty::DYNAMIC && within(ty, list[i]); assert(list.push(new)[i] == list[i]); }
    }
    pub(super) broadcast proof fn narrowed(list: Seq<Ty>, narrow: Ty, wide: Ty)
        requires #[trigger] within(narrow, wide), #[trigger] boxed(list, wide), wide != Ty::DYNAMIC,
        ensures boxed(list, narrow),
    {
        let i = choose |i: int| 0 <= i < list.len() && #[trigger] list[i] != Ty::DYNAMIC && within(wide, list[i]);
        assert(within(narrow, list[i]));
    }
}

mod model {
    use super::*;
    impl Locations {
        pub(crate) open(super) spec fn valid(&self, loc: LocId) -> bool {
            self.rows@.len() == self.parents@.len() == self.declared@.len() && descending(self.parents@) && loc.at() < self.rows@.len()
        }
        pub(crate) open(super) spec fn rep(&self, loc: LocId) -> nat { end(self.parents@, loc.at() as nat) }
        pub(crate) open(super) spec fn ty(&self, loc: LocId) -> Ty { self.rows@[self.rep(loc) as int].ty }
        pub(crate) open(super) spec fn whole(&self, loc: LocId) -> bool { self.objects@.contains(self.rep(loc) as usize) }
        pub(crate) open(super) spec fn annotation(&self, loc: LocId) -> Ty { self.declared@[self.rep(loc) as int] }
        pub(crate) open(super) spec fn describes(&self, loc: LocId, v: Content) -> bool {
            if self.whole(loc) { admits(self.ty(loc), v) } else { all_within(parts(v), self.ty(loc)) }
        }
        pub(crate) open(super) spec fn leads(&self, loc: LocId, root: LocId) -> bool {
            self.valid(loc) && self.valid(root) && self.rep(loc) == root.at() && self.rep(root) == root.at()
        }
        pub(crate) open(super) spec fn follows(&self, before: &Self) -> bool { forall |i: LocId, root: LocId| #[trigger] before.leads(i, root) ==> self.leads(i, root) }
        pub(crate) open(super) spec fn reads(&self, before: &Self) -> bool {
            self.follows(before) && self.outgrown == before.outgrown && forall |i: LocId| #![trigger self.ty(i)] #![trigger self.annotation(i)] before.valid(i) ==> self.ty(i) == before.ty(i) && self.whole(i) == before.whole(i) && self.annotation(i) == before.annotation(i)
        }
        pub(crate) open(super) spec fn boxes(&self, ty: Ty) -> bool { boxed(self.outgrown@, ty) }
        /// A location that holds a layout admits every object of the layout that reached it. Another one admits the value.
        pub(crate) open(super) spec fn stores(&self, before: &Self, loc: LocId, value: Ty) -> bool {
            &&& if before.whole(loc) { forall |v: Content| #[trigger] admits(value, v) ==> self.describes(loc, v) } else { !self.whole(loc) && within(value, self.ty(loc)) }
            &&& self.ty(loc) == Ty::DYNAMIC && self.whole(loc) == before.whole(loc) ==> self.boxes(value)
        }
        pub(crate) open(super) spec fn linked(&self, before: &Self, alias: LocId, root: LocId) -> bool {
            &&& self.rows == before.rows && self.objects == before.objects && self.outgrown == before.outgrown
            &&& self.leads(alias, root)
            &&& forall |i: LocId| #[trigger] before.valid(i) && before.annotation(i) != Ty::OPEN ==> self.annotation(i) != Ty::OPEN
            &&& forall |i: LocId| #[trigger] before.valid(i) ==> self.valid(i) && self.rep(i) == if before.rep(i) == alias.at() { root.at() as nat } else { before.rep(i) }
        }
    }
    /// Every value and object of two locations is still there once one of them leads to the other and takes over its type.
    pub(super) broadcast proof fn united(before: &Locations, linked: &Locations, after: &Locations, alias: LocId, root: LocId, value: Ty)
        requires #[trigger] linked.linked(before, alias, root), before.leads(alias, alias), before.leads(root, root), before.whole(alias) == before.whole(root),
            after.keeps(linked), within(before.ty(alias), value), value == Ty::DYNAMIC ==> linked.boxes(before.ty(alias)), #[trigger] after.stores(linked, root, value),
        ensures after.keeps(before),
    {
        broadcast use { crate::form::laws::lists, super::links::bounded, super::boxes::narrowed };
        assert forall |i: LocId| #[trigger] before.valid(i) && after.whole(i) == before.whole(i) && after.ty(i) == Ty::DYNAMIC implies after.boxes(before.ty(i)) by {
            assert(linked.valid(i) && linked.valid(root));
            if before.rep(i) == alias.at() { assert(after.boxes(value)); assert(boxed(linked.outgrown@, before.ty(alias)) ==> after.boxes(before.ty(alias))); }
        }
        assert forall |i: LocId| #[trigger] before.valid(i) implies after.rep(i) == after.rep(root) || before.rep(i) != alias.at() by { assert(linked.valid(i) && linked.valid(root)); }
        assert forall |i: LocId, v: Content| before.valid(i) && #[trigger] before.describes(i, v) implies after.describes(i, v) by {
            assert(linked.valid(i) && linked.valid(root));
            if before.rep(i) == alias.at() { assert(after.describes(root, v)); } else { assert(linked.describes(i, v)); }
        }
    }
    impl Storage for Locations {
        open(crate) spec fn covered(a: Ty, b: Ty) -> bool { within(a, b) }
        /// A location never loses a value or an object that it admitted, and aliases stay aliases.
        /// The values that a location held before it became dynamic are boxed.
        open(super) spec fn keeps(&self, before: &Self) -> bool {
            &&& forall |i: LocId| #[trigger] before.valid(i) ==> self.valid(i) && (self.whole(i) ==> before.whole(i)) && (before.annotation(i) != Ty::OPEN ==> self.annotation(i) != Ty::OPEN) && (self.whole(i) == before.whole(i) ==> within(before.ty(i), self.ty(i)))
            &&& forall |i: LocId, v: Content| before.valid(i) && #[trigger] before.describes(i, v) ==> self.describes(i, v)
            &&& forall |i: LocId| #[trigger] before.valid(i) && self.whole(i) == before.whole(i) && self.ty(i) == Ty::DYNAMIC ==> self.boxes(before.ty(i))
            &&& forall |ty: Ty| #[trigger] boxed(before.outgrown@, ty) ==> self.boxes(ty)
            &&& forall |i: LocId, j: LocId| before.valid(i) && before.valid(j) && #[trigger] before.rep(i) == #[trigger] before.rep(j) ==> self.rep(i) == self.rep(j)
        }
    }
}
}
