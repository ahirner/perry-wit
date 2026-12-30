use super::{
    HashMap, Idx, Slot,
    agenda::{Agenda, Dispatch},
    contexts::Contexts,
    index::{Bucket, Evidence, Index, Node, Query},
    instances::Candidates,
    property::{Provenance, Value},
    root::{Conversion, FramePlan},
};
use crate::engine::{postings::Postings, types::Aggregate};

use super::InstanceId;
#[cfg(test)]
use super::fact::Fact;
use crate::engine::construction::Interner;
use crate::engine::relation::Place;
use crate::engine::types::{Need, Ty, TyKind, TypeTable};
use perry_mir::worklist::Worklist;

#[cfg(test)]
use super::member::Access;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Reader(pub(super) InstanceId, pub(super) usize);

#[derive(Clone, Copy)]
pub(super) struct Emission<'a> {
    pub(super) frames: &'a Bodies,
    pub(super) code: &'a [super::body::Summary],
    pub(super) types: &'a TypeTable,
}

pub(super) struct Bodies {
    pub(super) groups: Vec<Postings<InstanceId>>,
    pub(super) plans: Vec<FramePlan>,
    pub(super) positions: Vec<usize>,
}
impl Bodies {
    pub(super) fn body(&self, id: InstanceId) -> &FramePlan {
        &self.plans[self.positions[id.index()]]
    }
}

pub(super) struct Transfer {
    pub(super) readers: HashMap<Bucket, Postings<Reader>>,
    pub(super) index: Index,
    pub(super) ready: Worklist<Reader>,
    #[cfg(test)]
    pub(super) offers: usize,
    #[cfg(test)]
    pub(super) probes: usize,
}

impl Default for Transfer {
    fn default() -> Self {
        let index = Index::empty();
        Self {
            readers: HashMap::default(),
            index,
            ready: Worklist::default(),
            #[cfg(test)]
            offers: 0,
            #[cfg(test)]
            probes: 0,
        }
    }
}

impl Transfer {
    pub(super) fn finish(&mut self, q: &mut Agenda, types: &TypeTable) {
        let mut i = self.index.seed(&q.pending, types);
        q.pending.clear();
        while i < self.index.len() {
            let (a, _visited) = self.index.record(i, types);
            #[cfg(test)]
            if matches!(a, Fact::Site(_)) {
                self.probes += _visited;
            }
            if let Some((node, _)) = a.relation() {
                if let Some(readers) = self.readers.get(&node.bucket()) {
                    notify(&mut self.ready, readers.as_slice());
                }
            }
            i += 1;
        }
        #[cfg(test)]
        {
            self.offers = self.index.offers;
        }
    }

    pub(super) fn take(&mut self) -> Option<Reader> {
        self.ready.take()
    }
}

struct Layouts<I> {
    checks: super::index::Checks,
    lifetimes: Option<super::index::Lifetimes>,
    render: crate::engine::construction::Pool<I>,
}

fn frame<I: Interner>(
    index: &mut Index,
    d: &Dispatch<'_>,
    work: &mut Contexts,
    i: usize,
    layouts: &mut Layouts<I>,
) -> Result<FramePlan, I::Error> {
    let id = InstanceId(i as u32);
    let node = &work.nodes[i];
    let owner = node.actor;
    let t = d.types;
    let summary = &d.code[d.frames.items[owner.index()].index()];
    let original = owner.resolve(Place::Result);
    let requests = &summary.requests;
    let contract = summary.contract;
    let params: &[Ty] = match contract {
        Some(c) => t.ty_slice(c.params),
        None => &[],
    };
    let mut registers = Vec::with_capacity(requests.len());
    let mut receiver = None;
    for j in 0..requests.len() {
        let local = owner.local(j as u32);
        let prior = if j < summary.arity as usize {
            index.demand(d, node, j as u32)
        } else {
            None
        };
        let at = match prior {
            Some(x) => x.source,
            None => index.projected(d, node, local),
        };
        let req = requests[j];
        let need = if j < params.len() {
            Need::Wit(params[j])
        } else if req == Ty::OPEN {
            Need::Store
        } else {
            Need::Guest(req)
        };
        let (observed, plan) =
            index.select(at, t, need, prior, &mut layouts.checks, &mut layouts.render)?;
        if j == 0 {
            receiver = match observed {
                Evidence::One(Value {
                    origin: Provenance::Object(id),
                    ..
                }) => d.frames.original(id),
                Evidence::Mixed if !summary.environment.is_empty() => {
                    index.factory(at, t, d.frames)
                }
                _ => None,
            };
        }
        registers.push(plan);
    }
    let demand = if summary.asynchronous {
        None
    } else {
        index.demand(d, node, summary.arity)
    };
    let slot = match demand {
        Some(x) => x.source,
        None => index.projected(d, node, original),
    };
    let need = match contract {
        Some(c) => Need::Wit(c.result),
        None => Need::Store,
    };

    let (value, plan) = index.select(
        slot,
        t,
        need,
        demand,
        &mut layouts.checks,
        &mut layouts.render,
    )?;
    let kept = plan.kept;
    let result = plan.site;
    let boundary = match contract {
        None => None,
        Some(c) => {
            let same = match (t.kind(c.result), value) {
                (TyKind::Fixed(Aggregate::Array(element)), Evidence::One(v))
                    if v.ty == c.result =>
                {
                    let elements = index.elements(owner.elements(), t);
                    matches!(v.origin, Provenance::Object(_))
                        && matches!(elements,Evidence::One(e) if e.ty==element)
                }
                (TyKind::Fixed(Aggregate::Array(_)), _) => false,
                (_, Evidence::One(v)) => v.ty == c.result,
                _ => false,
            };
            Some((
                layouts.render.signature(
                    t,
                    layouts.checks.recipes(),
                    params,
                    c.result,
                    registers.len(),
                )?,
                if kept && same {
                    Conversion::Identity
                } else {
                    Conversion::Adapt
                },
            ))
        }
    };
    let mut captures = Vec::with_capacity(summary.bindings.len());
    if !summary.bindings.is_empty() && layouts.lifetimes.is_none() {
        layouts.lifetimes = Some(index.lifetimes(t));
    }
    for j in 0..summary.bindings.len() {
        let plan = index.capture(
            &summary.bindings[j],
            owner,
            layouts.lifetimes.as_ref().unwrap(),
            t,
        );
        captures.push(plan);
    }
    let registers = std::rc::Rc::new(registers);
    let mut calls = Vec::with_capacity(summary.calls.len());
    for j in 0..summary.calls.len() {
        let out = work
            .require::<I>(d, index, &registers, i, j)
            .ok_or_else(I::invalid)?;
        calls.push(out.index());
    }
    let plan = FramePlan {
        template: d.frames.items[owner.index()],
        calls,
        receiver,
        owner: id,
        captures,
        registers,
        result: result.command(id.resolve(Place::Result), true),
        boundary,
    };
    Ok(plan)
}

impl Transfer {
    pub(super) fn plan<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        native: I,
        roots: usize,
    ) -> Result<Bodies, I::Error> {
        let t = d.types;
        let mut layouts = Layouts {
            checks: self.index.check(t, Query::Layout),
            lifetimes: None,
            render: crate::engine::construction::Pool::new(native),
        };
        let n = d.frames.items.len();
        let mut plans = Vec::with_capacity(n);

        let mut work = Contexts::new(roots, n);
        let mut i = 0;
        while i < work.nodes.len() {
            let plan = frame::<I>(&mut self.index, d, &mut work, i, &mut layouts)?;
            plans.push(plan);
            i += 1;
        }
        let candidates = Candidates { items: plans };
        let out = candidates.pack(work.groups);
        Ok(out)
    }

    #[cfg(test)]
    pub(super) fn values(&self, slot: Slot) -> impl Iterator<Item = Value> + '_ {
        self.index.column(slot).filter_map(|f| match f {
            Fact::Publish(_, v) => Some(v),
            _ => None,
        })
    }

    #[cfg(test)]
    pub(super) fn accesses(&self) -> impl Iterator<Item = Access> + '_ {
        self.index.accesses()
    }
}

fn notify(ready: &mut Worklist<Reader>, readers: &[Reader]) {
    for i in 0..readers.len() {
        ready.insert(readers[i]);
    }
}

impl Transfer {
    pub(super) fn subscribe(&mut self, slot: Node, r: Reader, _t: &TypeTable) {
        let readers = self
            .readers
            .entry(slot.bucket())
            .or_insert(Postings::empty());
        if !readers.as_slice().contains(&r) {
            readers.push(r);
        }
    }
    pub(super) fn lookup(&mut self, slot: Slot, t: &TypeTable) -> Evidence {
        self.index.elements(slot, t)
    }
}

impl Candidates {
    fn pack(self, groups: Vec<Postings<InstanceId>>) -> Bodies {
        let mut positions = self.partition();
        let plans = self.items;
        let mut unique = Vec::new();
        let mut i = 0;
        for candidate in plans {
            let leader = positions[i];
            positions[i] = if leader == i {
                let rank = unique.len();
                unique.push(candidate);
                rank
            } else {
                positions[leader]
            };
            i += 1;
        }
        let out = Bodies {
            groups,
            plans: unique,
            positions,
        };
        out
    }
}
