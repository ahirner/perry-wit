use super::{
    Idx,
    body::{Call, Effect, Summary},
};
use crate::engine::relation::Register;

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires code@.len()<=u32::MAX+1,ensures
    out.is_some()==defined(code@), out matches Some((mask,limit)) ==> mask@.len()==code@.len() && greatest(code@,mask@) && limit==limited(quota(roots as nat,code@)),
))]
pub(super) fn reusable(code: &[Summary], roots: usize) -> Option<(Vec<bool>, usize)> {
    let n = code.len();
    let mut users = Vec::with_capacity(n);
    let mut reuse = Vec::with_capacity(n);
    let mut work = Vec::new();
    proof_decl! {reveal(limited);reveal(quota);}
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant users@.len()==i,reuse@.len()==i, clean(users@,code@),
        stored(users@)==0, marked(reuse@,work@), forall |k:int| 0<=k<i && eligible(code@,k) ==> #[trigger] reuse@[k], forall |k:int| 0<=k<i && #[trigger] reuse@[k] ==> sterile(code@[k]),
    ))]
    for i in 0..n {
        proof_decl! { let ghost old=users@; }
        users.push(Vec::<usize>::new());
        proof_decl! { assert(users@.drop_last() =~= old); }
        let safe = code[i]
            .effects
            .iter()
            .position(
                #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==(*e is Allocate)))]
                |e: &Effect| -> bool { matches!(e, Effect::Allocate(..)) },
            )
            .is_none();
        proof_decl! { if eligible(code@,i as int) {
            let ghost m=choose |m:Seq<bool>| certificate(code@,m) && m[i as int];
            assert(safe);
        } }
        reuse.push(safe);
        if !safe {
            work.push(i);
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(invariant clean(users@,code@),users@.len()==n,stored(users@)==edges(code@.take(i as int)),count==limited(stored(users@)),
        forall |k:int| 0<=k<i ==> indexed(code@,users@,k,length(#[trigger] code@[k]))
    ))]
    for i in 0..n {
        proof_decl! { assert(code@.take(i+1).drop_last() =~= code@.take(i as int)); }
        let b = &code[i];
        count = count.saturating_add(b.calls.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant clean(users@,code@),users@.len()==n,stored(users@)==edges(code@.take(i as int))+j,
            forall |k:int| 0<=k<i ==> indexed(code@,users@,k,length(#[trigger] code@[k])),
            indexed(code@,users@,i as int,j as nat)
        ))]
        for j in 0..b.calls.len() {
            let callee = b.calls[j].callee.index();
            if callee >= n {
                return None;
            }
            proof_decl! { if eligible(code@,i as int) { link(code@,i as int,j as int); } }
            users[callee].push(i);
        }
    }

    let mut next = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant
        progress(code@,reuse@,work@,next as int),next<=work@.len(),
        decreases usize::MAX-next
    ))]
    while next < work.len() {
        proof_decl! {
            let ghost k=work@[next as int];
            assert(work@.contains(k)); assert(!reuse@[k as int]); assert(!eligible(code@,k as int));
        }
        let readers = &users[work[next]];
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            progress(code@,reuse@,work@,next as int),next<work@.len(),readers@==users@[work@[next as int] as int]@,
            forall |k:int| 0<=k<i ==> !reuse@[#[trigger] readers@[k] as int]
        ))]
        for i in 0..readers.len() {
            let at = readers[i];
            proof_decl! { assert(!eligible(code@,at as int)); }
            if reuse[at] {
                proof_decl! { assert(!work@.contains(at)); }
                reuse[at] = false;
                proof_decl! { let ghost old=work@; }
                work.push(at);
                proof_decl! { assert(work@.take(next as int) =~= old.take(next as int)); }
            }
        }
        proof_decl! { assert(work@.take(next+1) =~= work@.take(next as int).push(work@[next as int])); }
        next += 1;
    }
    proof_decl! { assert(certificate(code@,reuse@)); }
    let limit = count.saturating_add(roots);
    proof_decl! {
        let ghost n=edges(code@);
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
        && a.receiver == b.receiver
        && a.spread == b.spread
        && same(&a.arguments, &b.arguments)
}
