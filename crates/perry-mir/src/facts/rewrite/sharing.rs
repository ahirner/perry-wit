use super::ArgumentDomain;
use crate::scan::Comparisons;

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
        final(work).rows==old(work).rows,
        old(work).fields.probes()<=final(work).fields.probes()<=old(work).fields.probes()+requested@.len(),
        result.is_some() ==> final(work).fields.probes()==old(work).fields.probes()+requested@.len(),
))]
fn combine(
    existing: &[ArgumentDomain],
    requested: &[ArgumentDomain],
    work: &mut Comparisons,
) -> Option<Fit> {
    if existing.len() != requested.len() {
        return None;
    }
    let mut signature = Vec::with_capacity(existing.len());
    let mut width = 0u128;
    let mut growth = 0u128;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=existing.len(), existing.len()==requested.len(),
            work.rows==old(work).rows, work.fields.traversed(old(work).fields,i as nat),
            signature@.len()==i,
            forall|j:int| 0<=j<i ==> #[trigger] least((),existing@[j],requested@[j],signature@[j]),
            width==signature@.level(()),width<=64*i,
            growth+levels((),existing@.take(i as int))==width,
        decreases existing.len()-i,
    ))]
    while i < existing.len() {
        let (a, b) = work.fields.pair(existing, requested, i);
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
        proof! {
            assert(signature@.push(joint).drop_last() =~= signature@);
            crate::coverage::prefix(existing@,i as int);
        }
        signature.push(joint);
        i += 1;
    }
    proof! {
        assert(existing@.take(i as int) =~= existing@);
        pointwise((),existing@,requested@,signature@);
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
    work: &mut Comparisons,
) -> usize {
    let mut best: Option<(usize, Fit)> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant groups@==old(groups)@, identified(groups@,next), i<=groups.len(),
            optimal(groups@,requested@,i as nat,best),
            work.rows.traversed(old(work).rows,i as nat),
            old(work).fields.probes()<=work.fields.probes()<=old(work).fields.probes()+i*requested@.len(),
        decreases groups.len()-i,
    ))]
    while i < groups.len() {
        let candidate = combine(&work.rows.read(groups, i).signature, requested, work);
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
            crate::scan::rows(i as int,i+1,requested@.len() as int);
        }
        i += 1;
    }
    let id = if let Some((i, fit)) = best {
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
        }
        next
    };
    proof! { placement_history(old(groups)@,groups@,requested@,next,id,best); }
    id
}
