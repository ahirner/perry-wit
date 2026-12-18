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
pub(super) fn place(groups: &mut Vec<Group>, requested: &[ArgumentDomain], next: usize) -> usize {
    let mut best: Option<(usize, Fit)> = None;
    for (i, group) in groups.iter().enumerate() {
        if let Some(fit) = combine(&group.signature, requested) {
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
    }
    if let Some((i, fit)) = best {
        let chosen = &mut groups[i];
        chosen.signature = fit.signature;
        chosen.implementation
    } else {
        let signature = requested.to_vec();
        groups.push(Group {
            implementation: next,
            signature,
        });
        next
    }
}
