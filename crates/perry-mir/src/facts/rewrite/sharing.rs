use super::{ArgumentDomain, ImplementationId};

pub(super) struct Group {
    pub(super) implementation: ImplementationId,
    pub(super) signature: Vec<ArgumentDomain>,
}

struct Fit {
    signature: Vec<ArgumentDomain>,
    width: u128,
    growth: u128,
}

fn combine(existing: &[ArgumentDomain], requested: &[ArgumentDomain]) -> Option<Fit> {
    if existing.len() != requested.len() {
        return None;
    }
    let mut signature = Vec::with_capacity(existing.len());
    let mut width = 0u128;
    let mut growth = 0u128;
    for (&a, &b) in existing.iter().zip(requested) {
        let joint = match (a, b) {
            (ArgumentDomain::Integer(x), ArgumentDomain::Integer(y)) => {
                let common = x.exact_common(y)?;
                let bits = common.bits();
                width += bits as u128;
                growth += (bits - x.bits()) as u128;
                ArgumentDomain::Integer(common)
            }
            _ if a == b => a,
            _ => {
                return None;
            }
        };
        signature.push(joint);
    }
    Some(Fit {
        signature,
        width,
        growth,
    })
}

/// Choose the narrowest common signature. Ties prefer less widening of
/// existing callers, then the earliest reachable context.
pub(super) fn place(
    groups: &mut Vec<Group>,
    requested: &[ArgumentDomain],
    next: ImplementationId,
) -> ImplementationId {
    let best = groups
        .iter_mut()
        .filter_map(|group| Some((combine(&group.signature, requested)?, group)))
        .min_by_key(|(fit, _)| (fit.width, fit.growth));
    if let Some((fit, chosen)) = best {
        chosen.signature = fit.signature;
        chosen.implementation
    } else {
        groups.push(Group {
            implementation: next,
            signature: requested.to_vec(),
        });
        next
    }
}
