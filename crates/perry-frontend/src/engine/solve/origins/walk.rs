use super::{Members, OriginId, OriginNode, OriginSetId, OriginSets, OriginWord};
use smallvec::SmallVec;
use std::ops::Range;

pub(super) struct Walk {
    active: OriginWord,
    span: Range<usize>,
    pending: SmallVec<[OriginSetId; 4]>,
    #[cfg(test)]
    pub(super) probes: usize,
}

impl Members {
    #[inline]
    pub(super) fn walk(self) -> Walk {
        let mut pending = SmallVec::new();
        let active = match self {
            Self::One(id) => OriginWord::one(id),
            Self::Empty => OriginWord::empty(),
            Self::Set(id) => {
                pending.push(id);
                OriginWord::empty()
            }
        };
        Walk {
            active,
            pending,
            span: 0..0,
            #[cfg(test)]
            probes: 0,
        }
    }
}

impl Walk {
    #[inline]
    pub(super) fn next(&mut self, sets: &OriginSets) -> Option<OriginId> {
        self.active.pop().or_else(|| {
            self.load(sets)?;
            self.active.pop()
        })
    }

    #[inline]
    fn load(&mut self, sets: &OriginSets) -> Option<()> {
        #[cfg(test)]
        {
            self.probes += 1;
        }
        while self.span.is_empty() {
            match sets.node(self.pending.pop()?) {
                OriginNode::Words((start, end)) => self.span = start..end,
                OriginNode::Fork(_, [left, right]) => {
                    self.pending.push(right);
                    self.pending.push(left);
                }
            }
        }
        self.active = sets.pool()[self.span.start];
        self.span.start += 1;
        Some(())
    }

    pub(super) fn addition(&mut self, prior: &mut Self, sets: &OriginSets) -> Option<OriginId> {
        loop {
            if self.active.is_empty() {
                self.load(sets)?;
            }
            while prior.active.behind(self.active)
                && (!prior.pending.is_empty() || !prior.span.is_empty())
            {
                prior.load(sets)?;
            }
            self.active.exclude(prior.active);
            if let Some(id) = self.active.pop() {
                return Some(id);
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Difference {
    pub(super) current: Members,
    pub(super) prior: Members,
}

pub(super) enum Step {
    Done,
    Scan,
    Split([Difference; 2]),
}

impl Difference {
    pub(super) fn partition(self, sets: &OriginSets) -> Step {
        use Members::{Empty, One, Set};
        use OriginNode::{Fork, Words};
        if self.current == self.prior || self.current == Empty {
            return Step::Done;
        }
        match (self.current, self.prior) {
            (One(x), Set(k)) | (Set(k), One(x)) => {
                if let Words((start, end)) = sets.node(k)
                    && end - start == 1
                    && sets.pool()[start] == OriginWord::one(x)
                {
                    return Step::Done;
                }
            }
            (Set(a), Set(b)) => {
                if let (Fork(p, current), Fork(q, prior)) = (sets.node(a), sets.node(b)) {
                    // Align the higher fork. A smaller subtree lies entirely on one side.
                    let bit = p.trailing_zeros().max(q.trailing_zeros());
                    let split = |whole, pivot: u32, children: [OriginSetId; 2]| {
                        if pivot.trailing_zeros() == bit {
                            children.map(Set)
                        } else if pivot & (1 << bit) == 0 {
                            [whole, Empty]
                        } else {
                            [Empty, whole]
                        }
                    };
                    let current = split(self.current, p, current);
                    let prior = split(self.prior, q, prior);
                    return Step::Split([0, 1].map(|i| Self {
                        current: current[i],
                        prior: prior[i],
                    }));
                }
            }
            _ => {}
        }
        Step::Scan
    }
}
