use super::{Idx, InstanceId, TemplateId};
use crate::engine::relation::OriginId;

use crate::engine::relation::{FORMAL, GLOBAL, RETURNED};

#[derive(Clone, Copy)]
pub(super) enum Ingress {
    Dormant,
    Local,
    Via(InstanceId, usize),
}

#[derive(Default)]
pub(super) struct Activity(pub(super) Vec<Ingress>);

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) active: Activity,
    pub(super) source: Vec<Vec<OriginId>>,
    pub(super) homes: super::HashMap<(u32, u32), super::Slot>,
    pub(super) edges: Calls,
}

pub(super) struct Edge {
    pub(super) target: InstanceId,
    pub(super) inputs: Vec<crate::engine::relation::OriginId>,
    pub(super) fields: Vec<(crate::engine::relation::OriginId, super::Slot)>,
}

#[derive(Default)]
pub(super) struct Calls {
    rows: Vec<(u32, u32)>,
    entries: Vec<Option<Edge>>,
}

impl Calls {
    pub(super) fn reserve(&mut self, owner: InstanceId, site: usize, width: usize) -> Option<u32> {
        let i = owner.index();
        while self.rows.len() <= i {
            self.rows.push((0, 0));
        }
        let (base, n) = self.rows[i];
        if n > 0 {
            return if site < n as usize {
                Some(base + site as u32)
            } else {
                None
            };
        }
        let start = self.entries.len();
        if width > FORMAL as usize - start {
            return None;
        }
        for _j in 0..width {
            self.entries.push(None);
        }
        self.rows[i] = (start as u32, width as u32);
        Some((start + site) as u32)
    }

    pub(super) fn link(&mut self, _owner: InstanceId, _site: usize, k: u32, edge: Option<Edge>) {
        self.entries[k as usize] = edge;
    }

    pub(super) fn at(&self, owner: InstanceId, site: usize) -> Option<&Edge> {
        let (base, n) = *self.rows.get(owner.index())?;
        if site >= n as usize {
            return None;
        }
        self.entries
            .get(base.checked_add(site as u32)? as usize)?
            .as_ref()
    }
    #[cfg(test)]
    pub(super) fn count(&self) -> usize {
        self.entries.iter().filter(|e| e.is_some()).count()
    }
}

impl Frames {
    pub(super) fn allocate(&mut self, template: TemplateId) -> InstanceId {
        let id = InstanceId(self.items.len() as u32);
        self.items.push(template);
        id
    }
}

pub(super) struct Candidates {
    pub(super) items: Vec<FramePlan>,
}

use super::root::FramePlan;

impl FramePlan {
    fn same(&self, other: &Self, classes: &[usize]) -> bool {
        if self.result.storage != other.result.storage
            || self.registers.len() != other.registers.len()
            || self.calls.len() != other.calls.len()
        {
            return false;
        }
        for i in 0..self.registers.len() {
            if self.registers[i].site.storage != other.registers[i].site.storage {
                return false;
            }
        }
        for j in 0..self.calls.len() {
            if classes[self.calls[j]] != classes[other.calls[j]] {
                return false;
            }
        }
        true
    }
}
impl Candidates {
    fn refine(&self, prev: &[usize]) -> Vec<usize> {
        let mut next = Vec::with_capacity(self.items.len());
        let mut buckets: super::HashMap<(u32, usize), crate::engine::postings::Offsets> =
            super::HashMap::default();
        for i in 0..self.items.len() {
            let layout = &self.items[i];
            let key = (layout.template.0, prev[i]);
            let group = buckets
                .entry(key)
                .or_insert(crate::engine::postings::Offsets::empty());
            let mut r = i;
            for j in 0..group.as_slice().len() {
                let k = group.as_slice()[j];
                if layout.same(&self.items[k], prev) {
                    r = k;
                    break;
                }
            }
            if r == i {
                group.push(i);
            }
            next.push(r);
        }
        next
    }

    pub(super) fn partition(&self) -> Vec<usize> {
        let mut classes = vec![0; self.items.len()];
        loop {
            let next = self.refine(&classes);
            if next == classes {
                return next;
            }
            classes = next;
        }
    }
}

impl Frames {
    fn follow(&self, x: OriginId) -> Option<OriginId> {
        let (actor, k) = x.0;
        if actor < RETURNED {
            let Ingress::Via(caller, site) = *self.active.0.get((actor - FORMAL) as usize)? else {
                return None;
            };
            let edge = self.edges.at(caller, site)?;
            Some(*edge.inputs.get(k as usize)?)
        } else {
            let site = if actor >= GLOBAL {
                actor - GLOBAL
            } else {
                actor - RETURNED
            };
            let edge = self.edges.entries.get(site as usize)?.as_ref()?;
            let row = self.source.get(edge.target.index())?;
            if edge.inputs.len() >= row.len() {
                return None;
            }
            let pos = (edge.inputs.len() + 1).checked_add(k as usize)?;
            Some(*row.get(pos)?)
        }
    }

    /// Checkpoints at powers of two detect cycles without a visited set.
    pub(super) fn original(&self, id: OriginId) -> Option<OriginId> {
        let mut x = id;
        let mut checkpoint = x;
        let mut n = 0u64;
        while x.forwarded() {
            n = n.checked_add(1)?;
            if n & (n - 1) == 0 {
                checkpoint = x;
            }
            x = self.follow(x)?;
            if x == checkpoint {
                return None;
            }
        }
        Some(x)
    }
}
