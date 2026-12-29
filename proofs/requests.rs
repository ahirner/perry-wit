use vstd::prelude::*;

verus! {
/// A site names an obligation in a caller. The answer omits generated symbol numbers.
#[verifier::reject_recursive_types(S)]
pub struct Calls<S, K> {
    pub sites: ISet<S>,
    pub required: spec_fn(S) -> Option<K>,
    pub issued: spec_fn(S) -> Option<K>,
    pub accepted: bool,
}

impl<S, K> Calls<S, K> {
    pub open spec fn exact(self) -> bool {
        &&& self.accepted == (forall |s: S| #[trigger] self.sites.contains(s) ==> (self.required)(s).is_some())
        &&& forall |s: S| #[trigger] self.sites.contains(s) ==> (self.issued)(s) == (self.required)(s)
    }

    /// The new calls are themselves supported and do not change any original input.
    pub open spec fn extends(self, old: Self, keep: spec_fn(S) -> S) -> bool {
        &&& forall |s: S| #[trigger] old.sites.contains(s) ==>
            self.sites.contains(keep(s)) && (self.required)(keep(s)) == (old.required)(s)
        &&& forall |t: S| #[trigger] self.sites.contains(t) ==> (self.required)(t).is_some()
            || exists |s: S| #[trigger] old.sites.contains(s) && keep(s) == t
    }

    pub proof fn unrelated(self, old: Self, keep: spec_fn(S) -> S)
        requires self.exact(), old.exact(), self.extends(old,keep)
        ensures self.accepted == old.accepted,
            forall |s: S| #[trigger] old.sites.contains(s) ==> (self.issued)(keep(s)) == (old.issued)(s)
    {
        if old.accepted {
            assert forall |t: S| #[trigger] self.sites.contains(t) implies (self.required)(t).is_some() by {
                if (self.required)(t).is_none() {
                    let s = choose |s: S| #[trigger] old.sites.contains(s) && keep(s) == t;
                }
            }
        }
    }
}
}
