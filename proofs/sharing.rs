verus! {
type Code=Seq<Option<Summary>>;
type Users=Seq<Vec<usize>>;
use crate::law::total;
spec fn stored(r:Users)->nat{total(r,|v:Vec<usize>|v@.len())}
pub(super) open spec fn edges(c:Code)->nat{total(c,|b:Option<Summary>|length(b))}
broadcast use {Seq::<_>::lemma_take_len,crate::law::total_update,vstd::seq_lib::lemma_seq_contains_after_push};
pub(super) open spec fn identical(a:Call,b:Call)->bool {
    a.callee==b.callee && a.receiver==b.receiver && a.spread==b.spread && a.arguments@==b.arguments@
}
pub(super) closed spec fn defined(c:Code)->bool {
    forall |i:int| 0<=i<c.len() && (#[trigger] c[i]) is Some ==> {
        let b=c[i]->Some_0;
        forall |j:int| 0<=j<b.calls@.len() ==> {
            let k=(#[trigger] b.calls@[j]).callee.index() as int;
            k<c.len() && c[k] is Some
        }
    }
}
pub(super) proof fn callee(c:Code,i:int,j:int)
    requires defined(c), 0<=i<c.len(),c[i] is Some,0<=j<(c[i]->Some_0).calls@.len()
    ensures ({let k=(c[i]->Some_0).calls@[j].callee.index() as int; k<c.len() && c[k] is Some})
{}
pub(super) open spec fn length(b:Option<Summary>)->nat { match b {Some(x)=>x.calls@.len(),None=>0} }
pub(super) closed spec fn sterile(b:Option<Summary>)->bool { b matches Some(x) && forall |i:int| 0<=i<x.effects@.len() ==> !(#[trigger] x.effects@[i] is Allocate) }
spec fn eligible(c:Code,i:int)->bool {exists |m:Seq<bool>| certificate(c,m) && m[i]}
pub(super) closed spec fn greatest(c:Code,m:Seq<bool>)->bool {
    certificate(c,m) && (forall |i:int| 0<=i<c.len() && eligible(c,i) ==> #[trigger] m[i])
}
proof fn link(c:Code,i:int,j:int)
    requires 0<=i<c.len(),c[i] is Some,0<=j<(c[i]->Some_0).calls@.len(),eligible(c,i)
    ensures eligible(c,(c[i]->Some_0).calls@[j].callee.index() as int)
{
    let m=choose |m:Seq<bool>| certificate(c,m) && m[i];
    assert(m[(c[i]->Some_0).calls@[j].callee.index() as int]);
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
    c[i] matches Some(b) ==> forall |j:int| 0<=j<n ==> {
        let k=(#[trigger] b.calls@[j]).callee.index();
        k<r.len() && r[k as int]@.contains(i as usize)
    }
}
spec fn reached(q:Seq<usize>,r:Users,m:Seq<bool>,n:int)->bool{
    forall |x:usize,h:usize| #[trigger] q.take(n).contains(x) && #[trigger] r[x as int]@.contains(h) ==> !m[h as int]
}
pub(super) closed spec fn certificate(c:Code,m:Seq<bool>)->bool {
    &&& m.len()==c.len()
    &&& forall |i:int| 0<=i<c.len() && #[trigger] m[i] ==> {
        &&& sterile(c[i])
        &&& c[i] matches Some(b) ==> forall |j:int| 0<=j<b.calls@.len() ==> {
            let k=(#[trigger] b.calls@[j]).callee.index();
            k<m.len() && m[k as int]
        }
    }
}
proof fn certify(c:Code,r:Users,q:Seq<usize>,m:Seq<bool>)
    requires c.len()==m.len()==r.len()<=usize::MAX, marked(m,q),reached(q,r,m,q.len() as int),
        forall |i:int| 0<=i<c.len() && #[trigger] m[i] ==> sterile(c[i]),
        forall |k:int| 0<=k<c.len() ==> indexed(c,r,k,length(#[trigger] c[k]))
    ensures certificate(c,m)
{
    assert forall |i:int| 0<=i<c.len() && #[trigger] m[i] implies {
        &&& sterile(c[i])
        &&& c[i] matches Some(b) ==> forall |j:int| 0<=j<b.calls@.len() ==> {
            let k=(#[trigger] b.calls@[j]).callee.index(); k<m.len() && m[k as int]
        }
    } by {
        if let Some(b)=c[i] {
            assert forall |j:int| 0<=j<b.calls@.len() implies {
                let k=(#[trigger] b.calls@[j]).callee.index(); k<m.len() && m[k as int]
            } by {
                let k=b.calls@[j].callee.index();
                if !m[k as int] {
                    assert(q.contains(k));
                    assert(q.take(q.len() as int) =~= q); assert(r[k as int]@.contains(i as usize)); assert(!m[(i as usize) as int]);
                }
            }
        }
    }
}
}