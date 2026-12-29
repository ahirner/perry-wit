verus! {
type Code=Seq<Summary>;
#[verifier::opaque]
pub(super) closed spec fn quota(r:nat,c:Code)->nat {(r+sites(c))*sites(c)}
pub(super) open spec fn sites(c:Code)->nat { crate::law::total(c,|b:Summary|length(b)+b.callbacks@.len()) }

#[verifier::opaque]
pub(super) open spec fn limited(n:nat)->nat {if n<=usize::MAX {n} else {usize::MAX as nat}}
pub(super) open spec fn edges(c:Code)->nat{crate::law::total(c,|b:Summary|length(b))}
broadcast use {Seq::<_>::lemma_take_len,vstd::seq_lib::lemma_seq_contains_after_push};
pub(super) open spec fn identical(a:Call,b:Call)->bool {
    a.callee==b.callee && a.inputs.receiver==b.inputs.receiver && a.inputs.spread==b.inputs.spread && a.inputs.arguments@==b.inputs.arguments@
}
spec fn valid(b:Summary,n:nat,k:nat)->bool {forall |j:int| 0<=j<n ==> (#[trigger] b.calls@[j]).callee.index()<k}
pub(super) open spec fn defined(c:Code)->bool {
    forall |i:int,j:int| 0<=i<c.len() && 0<=j<c[i].calls@.len() ==> (#[trigger] c[i].calls@[j]).callee.index()<c.len()
}
pub(super) open spec fn length(b:Summary)->nat { b.calls@.len() }
pub(super) closed spec fn sterile(x:Summary)->bool { x.callbacks@.len()==0 && forall |i:int| 0<=i<x.effects@.len() ==> !(#[trigger] x.effects@[i] is Allocate) }
spec fn follows(b:Summary,m:Seq<bool>,n:int)->bool {
    forall |i:int| 0<=i<n ==> m[(#[trigger] b.calls@[i]).callee.index() as int]
}
spec fn accepts(c:Code,m:Seq<bool>,n:int)->bool {
    m.len()==c.len() && forall |i:int| 0<=i<n && #[trigger] m[i] ==> sterile(c[i]) && follows(c[i],m,c[i].calls@.len() as int)
}
pub(super) closed spec fn greatest(c:Code,m:Seq<bool>)->bool {
    accepts(c,m,c.len() as int) && forall |s:Seq<bool>| #[trigger] accepts(c,s,c.len() as int) ==> crate::dependencies::subset(s,m)
}

#[verifier::opaque]
spec fn calls(c:Code)->crate::law::Rule<int> {
    |i:int,j:Option<int>| 0<=i<c.len() && match j {
        None=>!sterile(c[i]),
        Some(k)=>exists |a:int| 0<=a<c[i].calls@.len() && (#[trigger] c[i].calls@[a]).callee.index()==k,
    }
}
proof fn trace(c:Code,m:Seq<bool>,i:int)
    requires defined(c),greatest(c,m),0<=i<c.len()
    ensures m[i]==!crate::law::reachable(calls(c),i)
{
    use crate::law::*;
    reveal(calls);
    let r=calls(c);
    obstruction(r,i);
    if m[i] {
        let keep=|k:int|0<=k<m.len() && m[k];
        assert(stable(r,keep));
        assert(survives(r,i));
    } else if survives(r,i) {
        let keep=choose |keep:Keep<int>|stable(r,keep) && keep(i);
        let b=Seq::new(c.len(),keep);
        assert forall |j:int| 0<=j<c.len() && #[trigger] b[j] implies
            sterile(c[j]) && follows(c[j],b,c[j].calls@.len() as int) by {
            assert(!r(j,None));
            assert forall |a:int| 0<=a<c[j].calls@.len() implies b[(#[trigger] c[j].calls@[a]).callee.index() as int] by {
                assert(r(j,Some(c[j].calls@[a].callee.index() as int)));
            }
        }
        assert(accepts(c,b,c.len() as int));
        assert(b[i]);
    }
}
pub(super) closed spec fn justified(c:Code,m:Seq<bool>)->bool {
    greatest(c,m) && forall |i:int| 0<=i<c.len() ==> #[trigger] m[i]==!crate::law::reachable(calls(c),i)
}

pub(super) closed spec fn permitted(c:Code,t:crate::TemplateId)->bool {
    !crate::law::reachable(calls(c),t.0 as int)
}
pub(super) proof fn eligible(c:Code,m:Seq<bool>,t:crate::TemplateId)
    requires justified(c,m),t.0<m.len(),m[t.0 as int]
    ensures permitted(c,t)
{}
}
