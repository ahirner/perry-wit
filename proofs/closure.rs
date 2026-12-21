use vstd::prelude::*;

verus! {
pub(crate) open spec fn closed<T>(e: ISet<T>, step: spec_fn(T, T) -> bool) -> bool {
    forall |x: T, y: T| #[trigger] e.contains(x) && #[trigger] step(x, y) ==> e.contains(y)
}

#[verifier::reject_recursive_types(T)]
pub(crate) struct Closure<T> {
    pub(crate) base: ISet<T>,
    pub(crate) seed: ISet<T>,
    pub(crate) step: spec_fn(T, T) -> bool,
}

impl<T> Closure<T> {
    pub(crate) open spec fn extends(self, m: ISet<T>) -> bool {
        self.base <= m && self.seed <= m
            && forall |x: T, y: T| #[trigger] m.contains(x) && !self.base.contains(x)
                && #[trigger] (self.step)(x, y) ==> m.contains(y)
    }

    pub(crate) open spec fn needed(self, x: T) -> bool {
        forall |m: ISet<T>| #[trigger] self.extends(m) ==> m.contains(x)
    }

    pub(crate) open spec fn least(self, e: ISet<T>) -> bool {
        &&& self.extends(e)
        &&& forall |x: T| #[trigger] e.contains(x) <==> self.needed(x)
        &&& closed(self.base, self.step) ==> (
            closed(e, self.step)
            && forall |m: ISet<T>| self.base <= m && self.seed <= m && #[trigger] closed(m, self.step) ==> e <= m
        )
    }

    pub(crate) proof fn step_needed(self, x: T, y: T)
        requires self.needed(x), !self.base.contains(x), (self.step)(x, y),
        ensures self.needed(y),
    {
        assert forall |m: ISet<T>| #[trigger] self.extends(m) implies m.contains(y) by {
            assert(m.contains(x));
        };
    }

    pub(crate) proof fn finish(self, e: ISet<T>)
        requires self.extends(e), forall |x: T| #[trigger] e.contains(x) ==> self.needed(x),
        ensures self.least(e),
    {
        assert forall |x: T| #[trigger] e.contains(x) <==> self.needed(x) by {
            if self.needed(x) { assert(self.extends(e)); }
        };
        if closed(self.base, self.step) {
            assert(closed(e, self.step));
            assert forall |m: ISet<T>| self.base <= m && self.seed <= m && #[trigger] closed(m, self.step)
                implies e <= m by { assert(self.extends(m)); };
        }
    }

    pub(crate) proof fn incremental_write(self, e: ISet<T>, anchor: T)
        requires
            self.base.contains(anchor),
            forall |y: T| #[trigger] self.seed.contains(y) ==> (self.step)(anchor, y),
            forall |x: T, y: T| #[trigger] self.base.contains(x) && #[trigger] (self.step)(x, y)
                ==> self.base.contains(y) || (x == anchor && self.seed.contains(y)),
            self.least(e),
        ensures
            self.base <= e,
            closed(e, self.step),
            forall |m: ISet<T>| self.base <= m && #[trigger] closed(m, self.step) ==> e <= m,
    {
        assert(closed(e, self.step));
        assert forall |m: ISet<T>| self.base <= m && #[trigger] closed(m, self.step) implies e <= m by {
            assert(m.contains(anchor) && self.seed <= m && self.extends(m));
        };
    }
}
}
