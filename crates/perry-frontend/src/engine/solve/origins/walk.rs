use super::Members;
pub(super) use super::sets::Sets;
use super::{OriginId, OriginNode, OriginSetId, OriginWord};
struct Window {
    at: usize,
    end: usize,
}

#[inline]
fn window<S: Sets>(sets: &S, id: OriginSetId, start: usize) -> Window {
    let mut key = id;
    let mut offset = start;
    loop {
        match sets.node(key) {
            OriginNode::Words { start: at, end } => {
                let block = Window {
                    at: at + offset,
                    end,
                };
                return block;
            }
            OriginNode::Fork { left, right, .. } => {
                let width = sets.node(left).len();
                if offset < width {
                    key = left;
                } else {
                    key = right;
                    offset -= width;
                }
            }
        }
    }
}

pub(super) struct Walk {
    active: OriginWord,
    rest: Option<OriginSetId>,
    span: Window,
    horizon: usize,
    #[cfg(test)]
    pub(super) probes: usize,
}

impl Members {
    #[inline]
    pub(super) fn walk(self) -> Walk {
        let (active, rest) = match self {
            Self::One(id) => (OriginWord::one(id), None),
            Self::Empty => (OriginWord::empty(), None),
            Self::Set(id) => (OriginWord::empty(), Some(id)),
        };
        Walk {
            active,
            rest,
            span: Window { at: 0, end: 0 },
            horizon: 0,
            #[cfg(test)]
            probes: 0,
        }
    }
}

impl Walk {
    #[inline]
    pub(super) fn next<S: Sets>(&mut self, sets: &S) -> Option<OriginId> {
        if !self.present(sets) {
            return None;
        }
        self.active.pop()
    }

    #[inline]
    fn present<S: Sets>(&mut self, sets: &S) -> bool {
        !self.active.is_empty() || self.load(sets)
    }

    #[inline]
    fn load<S: Sets>(&mut self, sets: &S) -> bool {
        #[cfg(test)]
        {
            self.probes += 1;
        }
        if self.span.at == self.span.end {
            if let Some(id) = self.rest {
                self.span = window(sets, id, self.horizon);
            }
            if self.span.at == self.span.end {
                return false;
            }
            self.horizon += self.span.end - self.span.at;
        }
        self.active = sets.pool()[self.span.at];
        self.span.at += 1;
        true
    }
}

impl Walk {
    pub(super) fn addition<S: Sets>(&mut self, prior: &mut Self, sets: &S) -> Option<OriginId> {
        loop {
            if !self.present(sets) {
                return None;
            }
            while prior.rest.is_some() && prior.active.behind(self.active) {
                if !prior.load(sets) {
                    prior.rest = None;
                    prior.horizon = 0;
                    break;
                }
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
    Split(Difference, Difference),
}

#[derive(Clone, Copy)]
struct Fork {
    id: OriginSetId,
    pivot: u32,
    left: OriginSetId,
    right: OriginSetId,
}

impl Members {
    fn fork<S: Sets>(self, sets: &S) -> Option<Fork> {
        let Self::Set(id) = self else {
            return None;
        };
        match sets.node(id) {
            OriginNode::Fork {
                left, right, pivot, ..
            } => Some(Fork {
                id,
                left,
                right,
                pivot,
            }),
            OriginNode::Words { .. } => None,
        }
    }
}

impl Fork {
    fn halves(self, bit: u32) -> (Members, Members) {
        if self.pivot.trailing_zeros() == bit {
            (Members::Set(self.left), Members::Set(self.right))
        } else if self.pivot & (1 << bit) == 0 {
            (Members::Set(self.id), Members::Empty)
        } else {
            (Members::Empty, Members::Set(self.id))
        }
    }
}

fn singleton<S: Sets>(sets: &S, id: OriginSetId, single: OriginId) -> bool {
    let word = OriginWord::one(single);
    let OriginNode::Words { start, end } = sets.node(id) else {
        return false;
    };
    end - start == 1 && sets.pool()[start] == word
}

impl Difference {
    pub(super) fn partition<S: Sets>(self, sets: &S) -> Step {
        if self.current == self.prior || self.current == Members::Empty {
            return Step::Done;
        }
        match (self.current, self.prior) {
            (Members::One(x), Members::Set(k)) | (Members::Set(k), Members::One(x)) => {
                if singleton(sets, k, x) {
                    return Step::Done;
                }
            }
            (Members::Set(_), Members::Set(_)) => {
                if let (Some(new), Some(old)) = (self.current.fork(sets), self.prior.fork(sets)) {
                    let bit = new.pivot.trailing_zeros().max(old.pivot.trailing_zeros());
                    let (a, b) = new.halves(bit);
                    let (p, q) = old.halves(bit);
                    let left = Self {
                        current: a,
                        prior: p,
                    };
                    let right = Self {
                        current: b,
                        prior: q,
                    };
                    return Step::Split(left, right);
                }
            }
            _ => {}
        }
        Step::Scan
    }
}
