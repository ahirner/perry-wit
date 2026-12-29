use super::dependencies::Dependencies;
use super::{
    Idx,
    body::{Call, Effect, Summary},
};
use crate::engine::relation::Register;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Scope {
    Same,
    Closed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires code@.len()<=u32::MAX+1,ensures
    out.is_some()==defined(code@), out matches Some((mask,limit,n)) ==> mask@.len()==code@.len() && n==limited(sites(code@)) && allowed(code@,mask@,scope) && limit==limited(quota(roots as nat,code@)),
))]
pub(super) fn reusable(
    code: &[Summary],
    roots: usize,
    scope: Scope,
) -> Option<(Vec<bool>, usize, usize)> {
    let n = code.len();
    let mut graph = Dependencies::new(n);
    proof_decl! {reveal(limited);reveal(quota);}
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant graph.valid(),graph.size()==n,
        graph.links()==edges(code@.take(i as int)),count==limited(sites(code@.take(i as int))),
        forall |k:int| 0<=k<i ==> valid(#[trigger] code@[k],length(code@[k]),code@.len()),
        forall |m:Seq<bool>| #[trigger] graph.admits(m) <==> accepts(code@,scope,m,i as int)
    ))]
    for i in 0..n {
        proof_decl! { assert(code@.take(i+1).drop_last() =~= code@.take(i as int)); }
        let b = &code[i];
        count = count
            .saturating_add(b.calls.len())
            .saturating_add(b.callbacks.len());
        let local = b.callbacks.is_empty()
            && (matches!(scope, Scope::Same) || b.links.is_empty())
            && b.effects
                .iter()
                .position(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures r==blocks(*e,scope)))]
                    |e: &Effect| -> bool {
                        match scope {
                            Scope::Same => matches!(e, Effect::Allocate(..)),
                            Scope::Closed => matches!(
                                e,
                                Effect::Copy(
                                    _,
                                    crate::engine::relation::Place::Outside
                                        | crate::engine::relation::Place::Exception
                                )
                            ),
                        }
                    },
                )
                .is_none();
        proof_decl! { assert(local==permitted(*b,scope)); }
        graph.constrain(i, local);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant graph.valid(),graph.size()==n,
            graph.links()==edges(code@.take(i as int))+j,valid(*b,j as nat,code@.len()),
            forall |m:Seq<bool>| #[trigger] graph.admits(m) <==> accepts(code@,scope,m,i as int) &&
                (m[i as int] ==> permitted(*b,scope) && follows(*b,m,j as int))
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
    let reuse = graph.greatest();
    proof_decl! {
        assert forall |m:Seq<bool>| #[trigger] accepts(code@,scope,m,code@.len() as int) implies crate::dependencies::subset(m,reuse@) by {
            assert(rules.admits(m));
        }
        assert forall |i:int| 0<=i<code@.len() implies #[trigger] reuse@[i]==!crate::law::reachable(calls(code@,scope),i)
            by { trace(code@,reuse@,i,scope); }
    }
    let limit = count.saturating_add(roots);
    proof_decl! {
        let ghost n=sites(code@);
        assert(limit*count<=(roots+n)*n) by(nonlinear_arith) requires limit<=roots+n,count<=n;
        if count>0 && limit==usize::MAX {
            assert(limit*count>=limit) by(nonlinear_arith) requires count>0;
        }
    }
    Some((reuse, limit.saturating_mul(count), count))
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
