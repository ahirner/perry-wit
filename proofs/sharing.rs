verus! {
type Code=Seq<Summary>;
#[verifier::opaque]
pub(super) open spec fn quota(r:nat,c:Code)->nat {(r+sites(c))*sites(c)}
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
spec fn blocks(e:Effect,scope:Scope)->bool {
    use crate::relation::Place;
    match scope {
        Scope::Same=>e is Allocate,
        Scope::Closed=>matches!(e,Effect::Copy(_,Place::Outside | Place::Exception)),
    }
}
spec fn permitted(x:Summary,scope:Scope)->bool {
    &&& x.callbacks@.len()==0 && (scope is Same || x.links@.len()==0)
    &&& forall |i:int| 0<=i<x.effects@.len() ==> !blocks(#[trigger] x.effects@[i],scope)
}
spec fn follows(b:Summary,m:Seq<bool>,n:int)->bool {
    forall |i:int| 0<=i<n ==> m[(#[trigger] b.calls@[i]).callee.index() as int]
}
spec fn accepts(c:Code,scope:Scope,m:Seq<bool>,n:int)->bool {
    m.len()==c.len() && forall |i:int| 0<=i<n && #[trigger] m[i] ==> permitted(c[i],scope) && follows(c[i],m,c[i].calls@.len() as int)
}
pub(super) closed spec fn greatest(c:Code,m:Seq<bool>,scope:Scope)->bool {
    accepts(c,scope,m,c.len() as int) && forall |s:Seq<bool>| #[trigger] accepts(c,scope,s,c.len() as int) ==> crate::dependencies::subset(s,m)
}

#[verifier::opaque]
pub(super) closed spec fn calls(c:Code,scope:Scope)->crate::law::Rule<int> {
    |i:int,j:Option<int>| 0<=i<c.len() && match j {
        None=>!permitted(c[i],scope),
        Some(k)=>exists |a:int| 0<=a<c[i].calls@.len() && (#[trigger] c[i].calls@[a]).callee.index()==k,
    }
}
proof fn trace(c:Code,m:Seq<bool>,i:int,scope:Scope)
    requires defined(c),greatest(c,m,scope),0<=i<c.len()
    ensures m[i]==!crate::law::reachable(calls(c,scope),i)
{
    use crate::law::*;
    reveal(calls);
    let r=calls(c,scope);
    obstruction(r,i);
    if m[i] {
        let keep=|k:int|0<=k<m.len() && m[k];
        assert(stable(r,keep));
        assert(survives(r,i));
    } else if survives(r,i) {
        let keep=choose |keep:Keep<int>|stable(r,keep) && keep(i);
        let b=Seq::new(c.len(),keep);
        assert forall |j:int| 0<=j<c.len() && #[trigger] b[j] implies
            permitted(c[j],scope) && follows(c[j],b,c[j].calls@.len() as int) by {
            assert(!r(j,None));
            assert forall |a:int| 0<=a<c[j].calls@.len() implies b[(#[trigger] c[j].calls@[a]).callee.index() as int] by {
                assert(r(j,Some(c[j].calls@[a].callee.index() as int)));
            }
        }
        assert(accepts(c,scope,b,c.len() as int));
        assert(b[i]);
    }
}
pub(super) open spec fn allowed(c:Code,m:Seq<bool>,scope:Scope)->bool {
    greatest(c,m,scope) && forall |i:int| 0<=i<c.len() ==> #[trigger] m[i]==!crate::law::reachable(calls(c,scope),i)
}


pub(super) open spec fn justified(c:Code,m:Seq<bool>)->bool {allowed(c,m,Scope::Same)}
pub(super) open spec fn usable(c:Code,i:int,scope:Scope)->bool { !crate::law::reachable(calls(c,scope),i) }
}
