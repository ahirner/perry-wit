verus! {
use crate::{adapters::Storage, form::within};
broadcast use { crate::form::laws::lists, links::halved, links::merged };

use links::{descending, end};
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
    proof fn bounded(p: Seq<LocId>, i: nat) ensures end(p, i) <= i decreases i { if i < p.len() && p[i as int].at() < i { bounded(p, p[i as int].at() as nat); } }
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

impl Locations {
    pub(super) closed spec fn valid(&self, loc: LocId) -> bool {
        self.rows@.len() == self.parents@.len() && descending(self.parents@) && loc.at() < self.rows@.len()
    }
    #[verifier::inline]
    spec fn rep(&self, loc: LocId) -> nat { end(self.parents@, loc.at() as nat) }
    /// The type that a location reads, through whichever alias.
    pub(super) closed spec fn ty(&self, loc: LocId) -> Ty { self.rows@[self.rep(loc) as int].ty }
    pub(super) closed spec fn leads(&self, loc: LocId, root: LocId) -> bool {
        self.valid(loc) && self.valid(root) && self.rep(loc) == root.at() && self.rep(root) == root.at()
    }
    /// Every location still leads to the same row, which holds the same type.
    pub(super) closed spec fn reads(&self, before: &Self) -> bool {
        &&& forall |i: LocId| before.valid(i) ==> #[trigger] self.ty(i) == before.ty(i)
        &&& forall |i: LocId, root: LocId| #[trigger] before.leads(i, root) ==> self.leads(i, root)
    }
    closed spec fn linked(&self, before: &Self, alias: LocId, root: LocId) -> bool {
        &&& self.rows == before.rows
        &&& self.leads(alias, root)
        &&& forall |i: LocId| #[trigger] before.valid(i) ==> self.valid(i) && self.rep(i) == if before.rep(i) == alias.at() { root.at() as nat } else { before.rep(i) }
    }
}
impl Storage for Locations {
    open(crate) spec fn covered(a: Ty, b: Ty) -> bool { within(a, b) }
    /// A location never loses a value that it admitted, and aliases stay aliases.
    closed spec fn keeps(&self, before: &Self) -> bool {
        &&& forall |i: LocId| #[trigger] before.valid(i) ==> self.valid(i) && within(before.ty(i), self.ty(i))
        &&& forall |i: LocId, j: LocId| before.valid(i) && before.valid(j) && #[trigger] before.rep(i) == #[trigger] before.rep(j) ==> self.rep(i) == self.rep(j)
    }
}
}
