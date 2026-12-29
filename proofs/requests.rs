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

use crate::law::{total,total_update};

/// The input gives each template a cost and a set of admissible data layouts.
/// Unit cost counts declarations. The length of the source instruction stream counts its copies.
pub open spec fn covers<K>(input: Seq<(nat, Set<K>)>, output: Seq<(u32,K)>) -> bool {
    forall |i:int| 0<=i<output.len() ==> {
        let (k,l)=#[trigger] output[i];
        k<input.len() && input[k as int].1.contains(l)
    }
}
pub open spec fn volume<K>(rows: Seq<(nat, Set<K>)>) -> nat {
    total(rows,|x:(nat,Set<K>)| x.0*x.1.len())
}
pub open spec fn billed<K>(input: Seq<(nat, Set<K>)>, output: Seq<(u32,K)>) -> nat {
    total(output,|row:(u32,K)| if row.0<input.len() { input[row.0 as int].0 } else { 0nat })
}
pub open spec fn linear<K>(output: Seq<(u32,K)>) -> bool {
    &&& output.no_duplicates()
    &&& forall |input: Seq<(nat,Set<K>)>| #[trigger] covers(input,output) ==>
        billed(input,output) <= volume(input)
}
pub proof fn charge_once<K>(rows: Seq<(u32,K)>)
    requires rows.no_duplicates()
    ensures linear(rows)
{
    assert forall |a:Seq<(nat,Set<K>)>| #[trigger] covers(a,rows)
        implies billed(a,rows) <= volume(a) by { spend(a,rows); }
}
proof fn spend<K>(a:Seq<(nat,Set<K>)>,rows:Seq<(u32,K)>)
    requires covers(a,rows), rows.no_duplicates()
    ensures billed(a,rows) <= volume(a)
    decreases rows.len()
{
    if rows.len()==0 {return;}
    let (k,l)=rows.last();
    let i=k as int;
    let (w,s)=a[i];
    let b=a.update(i,(w,s.remove(l)));
    let p=rows.drop_last();
    assert forall |j:int| 0<=j<p.len() implies {
        let (u,v)=#[trigger] p[j];
        u<b.len() && b[u as int].1.contains(v)
    } by {
        assert(rows[j]!=rows[rows.len()-1]);
    }
    spend(b,p);
    total_update(a,i,(w,s.remove(l)),|x:(nat,Set<K>)| x.0*x.1.len());
    assert(w*s.len()==w*s.remove(l).len()+w) by {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(w as int,s.remove(l).len() as int,1);
    }
    assert((|x:(u32,K)| if x.0<b.len() { b[x.0 as int].0 } else { 0nat }) =~= (|x:(u32,K)| if x.0<a.len() { a[x.0 as int].0 } else { 0nat }));
}
}
