verus! {
type Code=Seq<Summary>;
#[verifier::opaque]
pub(super) closed spec fn quota(r:nat,c:Code)->nat {(r+edges(c))*edges(c)}

#[verifier::opaque]
pub(super) open spec fn limited(n:nat)->nat {if n<=usize::MAX {n} else {usize::MAX as nat}}
type Users=Seq<Vec<usize>>;
use crate::law::total;
spec fn stored(r:Users)->nat{total(r,|v:Vec<usize>|v@.len())}
pub(super) open spec fn edges(c:Code)->nat{total(c,|b:Summary|length(b))}
broadcast use {Seq::<_>::lemma_take_len,crate::law::total_update,vstd::seq_lib::lemma_seq_contains_after_push};
pub(super) open spec fn identical(a:Call,b:Call)->bool {
    a.callee==b.callee && a.receiver==b.receiver && a.spread==b.spread && a.arguments@==b.arguments@
}
pub(super) open spec fn defined(c:Code)->bool {
    forall |i:int,j:int| 0<=i<c.len() && 0<=j<c[i].calls@.len() ==> (#[trigger] c[i].calls@[j]).callee.index()<c.len()
}
pub(super) open spec fn length(b:Summary)->nat { b.calls@.len() }
pub(super) closed spec fn sterile(x:Summary)->bool { forall |i:int| 0<=i<x.effects@.len() ==> !(#[trigger] x.effects@[i] is Allocate) }
spec fn eligible(c:Code,i:int)->bool {exists |m:Seq<bool>| certificate(c,m) && m[i]}
pub(super) closed spec fn greatest(c:Code,m:Seq<bool>)->bool {
    certificate(c,m) && (forall |i:int| 0<=i<c.len() && eligible(c,i) ==> #[trigger] m[i])
}
proof fn link(c:Code,i:int,j:int)
    requires 0<=i<c.len(),0<=j<c[i].calls@.len(),eligible(c,i)
    ensures eligible(c,c[i].calls@[j].callee.index() as int)
{
    let m=choose |m:Seq<bool>| certificate(c,m) && m[i];
    assert(m[c[i].calls@[j].callee.index() as int]);
}
spec fn clean(r:Users,c:Code)->bool {
    forall |i:int,j:int| 0<=i<r.len() && 0<=j<r[i]@.len() ==> #[trigger] r[i]@[j]<c.len() && (eligible(c,r[i]@[j] as int) ==> eligible(c,i))
}
spec fn marked(m:Seq<bool>,q:Seq<usize>)->bool {
    &&& q.no_duplicates()
    &&& forall |i:int| 0<=i<q.len() ==> #[trigger] q[i]<m.len()
    &&& forall |i:usize| i<m.len() ==> (#[trigger] q.contains(i) <==> !m[i as int])
}
spec fn indexed(c:Code,r:Users,i:int,n:nat)->bool{
    forall |j:int| 0<=j<n ==> {
        let k=(#[trigger] c[i].calls@[j]).callee.index();
        k<r.len() && r[k as int]@.contains(i as usize)
    }
}
spec fn stable(c:Code,m:Seq<bool>,blocked:spec_fn(usize)->bool)->bool {
    forall |i:int| 0<=i<m.len() && #[trigger] m[i] ==> {
        &&& sterile(c[i])
        &&& forall |j:int| 0<=j<c[i].calls@.len() ==> {
            let k=(#[trigger] c[i].calls@[j]).callee.index();
            k<c.len() && !blocked(k)
        }
    }
}
spec fn certificate(c:Code,m:Seq<bool>)->bool {
    m.len()==c.len() && stable(c,m,|k:usize|!m[k as int])
}
spec fn progress(c:Code,m:Seq<bool>,q:Seq<usize>,n:int)->bool {
    &&& m.len()==c.len() && marked(m,q)
    &&& stable(c,m,|k:usize|q.take(n).contains(k))
    &&& forall |i:int| 0<=i<m.len() && eligible(c,i) ==> #[trigger] m[i]
}
}
