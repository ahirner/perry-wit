use super::ArgumentDomain;

pub(super) struct Group {
    pub(super) implementation: usize,
    pub(super) signature: Vec<ArgumentDomain>,
}

struct Fit {
    signature: Vec<ArgumentDomain>,
    width: u128,
    growth: u128,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() ==> result.unwrap().sound(existing@,requested@),
        result.is_none() ==> impossible(existing@,requested@),
        final(work).probes@==old(work).probes@+1,
        old(work).examined@<=final(work).examined@<=old(work).examined@+requested@.len(),
        result.is_some() ==> final(work).examined@==old(work).examined@+requested@.len(),
))]
fn combine(
    existing: &[ArgumentDomain],
    requested: &[ArgumentDomain],
    #[cfg(verus_keep_ghost)] work: &mut PairWork,
) -> Option<Fit> {
    proof! {work.probes@=work.probes@+1;}
    if existing.len() != requested.len() {
        return None;
    }
    let mut signature = Vec::with_capacity(existing.len());
    let mut width = 0u128;
    let mut growth = 0u128;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=existing.len(), existing.len()==requested.len(),
            work.probes@==old(work).probes@+1, work.examined@==old(work).examined@+i,
            signature@.len()==i,
            forall|j:int| 0<=j<i ==> #[trigger] signature@[j].hull(existing@[j],requested@[j]),
            width==size_of_args(signature@,i as nat),width<=64*i,
            growth+size_of_args(existing@,i as nat)==width,
        decreases existing.len()-i,
    ))]
    while i < existing.len() {
        let (a, b) = (existing[i], requested[i]);
        proof! {work.examined@=work.examined@+1;}
        let joint = match (a, b) {
            (ArgumentDomain::Integer(x), ArgumentDomain::Integer(y)) => {
                let joint = x.exact_common(y);
                proof! {if joint.is_none() {blocked(existing@,requested@,i as int);}}
                let common = joint?;
                let bits = common.bits();
                width += bits as u128;
                growth += (bits - x.bits()) as u128;
                ArgumentDomain::Integer(common)
            }
            _ if a == b => a,
            _ => {
                proof! { blocked(existing@,requested@,i as int); }
                return None;
            }
        };
        proof! { append_pair(existing@,requested@,signature@,i as int,joint); }
        signature.push(joint);
        i += 1;
    }
    Some(Fit {
        signature,
        width,
        growth,
    })
}

/// Choose the narrowest common signature. Ties prefer less widening of
/// existing callers, then the earliest reachable context.
#[cfg_attr(verus_keep_ghost, verus_spec(id =>
    requires identified(old(groups)@,next),
    ensures selection(old(groups)@, final(groups)@,requested@,next,id,*old(work),*final(work)),
))]
pub(super) fn place(
    groups: &mut Vec<Group>,
    requested: &[ArgumentDomain],
    next: usize,
    #[cfg(verus_keep_ghost)] work: &mut PairWork,
) -> usize {
    let mut best: Option<(usize, Fit)> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant groups@==old(groups)@, identified(groups@,next), i<=groups.len(),
            optimal(groups@,requested@,i as nat,best),
            work.probes@==old(work).probes@+i,
            old(work).examined@<=work.examined@<=old(work).examined@+i*requested@.len(),
        decreases groups.len()-i,
    ))]
    while i < groups.len() {
        let candidate = combine(
            &groups[i].signature,
            requested,
            #[cfg(verus_keep_ghost)]
            work,
        );
        proof_decl! { let ghost previous=best; let ghost proposal=candidate; }
        if let Some(fit) = candidate {
            let improves = match &best {
                None => true,
                Some((_, old)) => {
                    fit.width < old.width || fit.width == old.width && fit.growth < old.growth
                }
            };
            if improves {
                best = Some((i, fit));
            }
        }
        proof! {
            extend_best(groups@,requested@,i,previous,proposal,best);
            assert((i+1)*requested@.len()==i*requested@.len()+requested@.len()) by(nonlinear_arith);
        }
        i += 1;
    }
    if let Some((i, fit)) = best {
        proof! { keep_best(groups@,requested@,next,groups@[i as int].implementation,best); }
        let chosen = &mut groups[i];
        chosen.signature = fit.signature;
        chosen.implementation
    } else {
        let mut signature = Vec::with_capacity(requested.len());
        signature.extend_from_slice(requested);
        groups.push(Group {
            implementation: next,
            signature,
        });
        proof! {
            assert(groups@.drop_last() =~= old(groups)@);
            assert(groups@.last().signature@ =~= requested@);
            assert(optimal(old(groups)@,requested@,old(groups)@.len(),None));
            assert(placed(old(groups)@,groups@,requested@,next,next,None));
            placement_history(old(groups)@,groups@,requested@,next,next,None);
        }
        next
    }
}
