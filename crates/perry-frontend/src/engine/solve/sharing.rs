use super::{
    Idx, IdxVec, TemplateId,
    body::{Call, Effect, Summary},
};

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires code@.len()<=u32::MAX+1,ensures
    defined(code@) ==> out is Some, out matches Some(mask) ==> mask@.len()==code@.len() && greatest(code@,mask@),
))]
pub(super) fn reusable(code: &IdxVec<TemplateId, Option<Summary>>) -> Option<Vec<bool>> {
    let n = code.len();
    let mut users = Vec::with_capacity(n);
    let mut reuse = Vec::with_capacity(n);
    let mut work = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant users@.len()==i,reuse@.len()==i, clean(users@,code@),
        stored(users@)==0, marked(reuse@,work@), forall |k:int| 0<=k<i && eligible(code@,k) ==> #[trigger] reuse@[k], forall |k:int| 0<=k<i && #[trigger] reuse@[k] ==> sterile(code@[k]),
    ))]
    for i in 0..n {
        proof_decl! { let ghost old=users@; }
        users.push(Vec::<usize>::new());
        proof_decl! { assert(users@.drop_last() =~= old); }
        let safe = match &code[code.id_at(i)] {
            Some(b) => b
                .effects
                .iter()
                .position(
                    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==(*e is Allocate)))]
                    |e: &Effect| -> bool { matches!(e, Effect::Allocate(..)) },
                )
                .is_none(),
            None => false,
        };
        proof_decl! { if eligible(code@,i as int) {
            let ghost m=choose |m:Seq<bool>| certificate(code@,m) && m[i as int];
            assert(safe);
        } }
        reuse.push(safe);
        if !safe {
            work.push(i);
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(invariant clean(users@,code@),users@.len()==n,stored(users@)==edges(code@.take(i as int)),
        forall |k:int| 0<=k<i ==> indexed(code@,users@,k,length(#[trigger] code@[k]))
    ))]
    for i in 0..n {
        proof_decl! { assert(code@.take(i+1).drop_last() =~= code@.take(i as int)); }
        let Some(b) = &code[code.id_at(i)] else {
            continue;
        };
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
        forall |k:int| 0<=k<n && eligible(code@,k) ==> #[trigger] reuse@[k],
            reuse@.len()==n,marked(reuse@,work@),next<=work@.len(),
        reached(work@,users@,reuse@,next as int),
        forall |k:int| 0<=k<n && #[trigger] reuse@[k] ==> sterile(code@[k]),
        decreases usize::MAX-next
    ))]
    while next < work.len() {
        proof_decl! {
            let ghost k=work@[next as int];
            assert(work@.contains(k)); assert(!reuse@[k as int]); assert(!eligible(code@,k as int));
        }
        let readers = &users[work[next]];
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |k:int| 0<=k<n && eligible(code@,k) ==> #[trigger] reuse@[k],
            reuse@.len()==n,marked(reuse@,work@),next<work@.len(),readers@==users@[work@[next as int] as int]@,
            reached(work@,users@,reuse@,next as int),
            forall |k:int| 0<=k<n && #[trigger] reuse@[k] ==> sterile(code@[k]),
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
    proof_decl! { certify(code@,users@,work@,reuse@); }
    Some(reuse)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out == (a@==b@)))]
pub(super) fn same(a: &[usize], b: &[usize]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant forall |k:int| 0<=k<i ==> a@[k]==b@[k]))]
    for i in 0..a.len() {
        if a[i] != b[i] {
            return false;
        }
    }
    proof_decl! { assert(a@ =~= b@); }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==identical(*a,*b)))]
pub(super) fn same_binding(a: &Call, b: &Call) -> bool {
    a.callee == b.callee
        && a.receiver == b.receiver
        && a.spread == b.spread
        && same(&a.arguments, &b.arguments)
}
