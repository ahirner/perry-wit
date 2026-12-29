use super::dependencies::Dependencies;
use super::{
    Idx,
    body::{Call, Effect, Summary},
};
use crate::engine::relation::Register;

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires code@.len()<=u32::MAX+1,ensures
    out.is_some()==defined(code@), out matches Some((mask,limit)) ==> mask@.len()==code@.len() && justified(code@,mask@) && limit==limited(quota(roots as nat,code@)),
))]
pub(super) fn reusable(code: &[Summary], roots: usize) -> Option<(Vec<bool>, usize)> {
    let n = code.len();
    let mut graph = Dependencies::new(n);
    proof_decl! {reveal(limited);reveal(quota);}
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant graph.valid(),graph.size()==n,
        graph.links()==edges(code@.take(i as int)),count==limited(sites(code@.take(i as int))),
        forall |k:int| 0<=k<i ==> valid(#[trigger] code@[k],length(code@[k]),code@.len()),
        forall |m:Seq<bool>| #[trigger] graph.admits(m) <==> accepts(code@,m,i as int)
    ))]
    for i in 0..n {
        proof_decl! { assert(code@.take(i+1).drop_last() =~= code@.take(i as int)); }
        let b = &code[i];
        count = count
            .saturating_add(b.calls.len())
            .saturating_add(b.callbacks.len());
        let permitted = b.callbacks.is_empty()
            && b.effects
                .iter()
                .position(
                    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==(*e is Allocate)))]
                    |e: &Effect| -> bool { matches!(e, Effect::Allocate(..)) },
                )
                .is_none();
        graph.constrain(i, permitted);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant graph.valid(),graph.size()==n,
            graph.links()==edges(code@.take(i as int))+j,valid(*b,j as nat,code@.len()),
            forall |m:Seq<bool>| #[trigger] graph.admits(m) <==> accepts(code@,m,i as int) &&
                (m[i as int] ==> sterile(*b) && follows(*b,m,j as int))
        ))]
        for j in 0..b.calls.len() {
            let callee = b.calls[j].callee.index();
            if callee >= n {
                return None;
            }
            graph.require(i, callee);
        }
    }
    proof_decl! {let ghost rules=graph;}
    let (reuse, _) = graph.greatest();
    proof_decl! {
        assert forall |m:Seq<bool>| #[trigger] accepts(code@,m,code@.len() as int) implies crate::dependencies::subset(m,reuse@) by {
            assert(rules.admits(m));
        }
        assert forall |i:int| 0<=i<code@.len() implies #[trigger] reuse@[i]==!crate::law::reachable(calls(code@),i)
            by { trace(code@,reuse@,i); }
    }
    let limit = count.saturating_add(roots);
    proof_decl! {
        let ghost n=sites(code@);
        assert(limit*count<=(roots+n)*n) by(nonlinear_arith) requires limit<=roots+n,count<=n;
        if count>0 && limit==usize::MAX {
            assert(limit*count>=limit) by(nonlinear_arith) requires count>0;
        }
    }
    Some((reuse, limit.saturating_mul(count)))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out == (a@==b@)))]
pub(super) fn same(a: &[Register], b: &[Register]) -> bool {
    let equal = a == b;
    proof_decl! {assert(equal ==> a@ =~= b@);}
    equal
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==identical(*a,*b)))]
pub(super) fn same_binding(a: &Call, b: &Call) -> bool {
    a.callee == b.callee
        && a.inputs.receiver == b.inputs.receiver
        && a.inputs.spread == b.inputs.spread
        && same(&a.inputs.arguments, &b.inputs.arguments)
}
