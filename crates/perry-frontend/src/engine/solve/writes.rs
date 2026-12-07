//! Local writes in lexical regions and their selected callees.
use super::*;
use crate::engine::BodyOwner;
use crate::engine::types::{ExprIdx, RegionId, WriteSpan};
use std::collections::HashSet;

type Site = (Option<InstanceId>, RegionId);

/// Locals that the code of each region assigns, directly or in a selected callee, by the body
/// that runs it.
#[derive(Default)]
pub(crate) struct WriteEffects {
    regions: IdxVec<RegionId, WriteSpan>,
    writes: Pool<WriteSpan, (BodyOwner, LocalId)>,
    /// The callee bodies that each call site runs, by the body that makes the call.
    calls: Vec<((BodyOwner, ExprIdx), (RegionId, BodyOwner))>,
}

impl WriteEffects {
    pub(crate) fn locals(
        &self,
        region: RegionId,
        owner: BodyOwner,
    ) -> impl Iterator<Item = LocalId> + '_ {
        let rows = &self.writes[self.regions[region]];
        let start = rows.partition_point(|row| row.0 < owner);
        rows.iter()
            .skip(start)
            .take_while(move |row| row.0 == owner)
            .map(|row| row.1)
    }

    /// The locals that the calls at `site` in `owner` may assign.
    pub(crate) fn call_locals(
        &self,
        owner: BodyOwner,
        site: ExprIdx,
    ) -> impl Iterator<Item = LocalId> + '_ {
        let key = (owner, site);
        let start = self.calls.partition_point(|row| row.0 < key);
        self.calls[start..]
            .iter()
            .take_while(move |row| row.0 == key)
            .flat_map(|&(_, (region, callee))| self.locals(region, callee))
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn invalidate_writes(
        &self,
        s: &mut EvalState<'h>,
        body: &'h [Stmt],
        expressions: impl IntoIterator<Item = &'h Expr>,
    ) {
        if s.guards.depth() == 0 {
            return;
        }
        let index = self.index;
        let mut pending = Vec::new();
        index
            .regions
            .of(&index.expressions, body, expressions, &mut |region| {
                pending.push((Some(s.inst), region))
            });
        self.kill_writes(s, pending);
    }

    /// After `expr` evaluates, end the guards on the locals its calls may assign.
    pub(super) fn invalidate_call(&self, s: &mut EvalState<'h>, expr: &Expr) {
        if s.guards.depth() == 0 {
            return;
        }
        let Some(site) = self.index.expressions.index(expr) else {
            return;
        };
        let mut pending = Vec::new();
        self.called(s.inst, site, |callee| {
            self.body_regions(callee, |region| pending.push((Some(callee), region)));
        });
        self.kill_writes(s, pending);
    }

    /// The instances that the operation at `site` runs before it completes. Creating a
    /// closure or a class value calls nothing, and promise reactions and timers run later.
    fn called(&self, inst: InstanceId, site: ExprIdx, mut callee: impl FnMut(InstanceId)) {
        let Some(&entry) = self.inst_sites[inst].get(site) else {
            return;
        };
        let resolution = entry.resolution.filter(|resolution| {
            !matches!(
                resolution,
                SiteResolution::Boxed { .. }
                    | SiteResolution::ClassValue(..)
                    | SiteResolution::PromiseReaction { .. }
                    | SiteResolution::TimerStart { .. }
            )
        });
        let entry = SiteEntry {
            resolution,
            ..entry
        };
        self.for_each_site_target(&entry, &mut callee, |_| {});
    }

    fn body_regions(&self, callee: InstanceId, mut found: impl FnMut(RegionId)) {
        let index = self.index;
        let body = index.view(self.instances[callee].template).body;
        index.regions.of(&index.expressions, body, [], &mut found);
    }

    fn kill_writes(&self, s: &mut EvalState<'h>, mut pending: Vec<Site>) {
        let mut visited = HashSet::new();
        while let Some(site) = pending.pop() {
            if visited.insert(site) {
                self.visit_writes(
                    site,
                    |id| s.guards.assign(id),
                    |callee| pending.push(callee),
                );
            }
        }
    }

    fn visit_writes(
        &self,
        (owner, region): Site,
        mut write: impl FnMut(LocalId),
        mut call: impl FnMut(Site),
    ) {
        let index = self.index;
        let indexed = &index.source_regions[region];
        let mut callee = |instance, template| {
            let body = index.view(template).body;
            let found = &mut |region| call((instance, region));
            index.regions.of(&index.expressions, body, [], found);
        };
        let events = &index.events;
        let boundary = |site| events.partition_point(|&(key, _)| key < (indexed.template, site));
        for &(_, expr) in &events[boundary(indexed.sites.start)..boundary(indexed.sites.end)] {
            match expr {
                Expr::LocalSet(id, _) | Expr::Update { id, .. } => write(*id),
                Expr::Closure { func_id, .. } | Expr::FuncRef(func_id) => {
                    if let Some(t) = index.template_of_func(*func_id) {
                        callee(None, t);
                    }
                }
                _ => {}
            }
        }
        if let Some(inst) = owner {
            for (_, entry) in self.inst_sites[inst].range(indexed.sites.clone()) {
                self.for_each_site_target(
                    entry,
                    |id| callee(Some(id), self.instances[id].template),
                    |_| {},
                );
            }
        }
    }

    pub(super) fn write_effects(&self, init: InstanceId, live: &BitSet) -> WriteEffects {
        let mut owners = self.index.views.filled(vec![None]);
        for (id, inst) in self.instances.iter_enumerated() {
            if live.contains(id.index()) {
                owners[inst.template].push(Some(id));
            }
        }
        let regions = &self.index.source_regions;
        let mut callers = HashMap::<_, Vec<_>>::new();
        let mut pending = Vec::new();
        for (region, indexed) in regions.iter_enumerated() {
            for &id in &owners[indexed.template] {
                let site = (id, region);
                self.visit_writes(
                    site,
                    |local| pending.push((site, local)),
                    |callee| callers.entry(callee).or_default().push(site),
                );
            }
        }
        let mut seen = HashSet::new();
        while let Some((site, local)) = pending.pop() {
            if seen.insert((site, local))
                && let Some(parents) = callers.get(&site)
            {
                pending.extend(parents.iter().map(|&parent| (parent, local)));
            }
        }
        let instance_owner = |id: InstanceId| match id == init {
            true => BodyOwner::Initializer,
            false => BodyOwner::Function(self.instances[id].emitted_func_id),
        };
        let mut rows: Vec<_> = seen
            .into_iter()
            .map(|((id, region), local)| {
                let owner = match id {
                    Some(id) => instance_owner(id),
                    None => BodyOwner::Function(self.index.view(regions[region].template).func_id),
                };
                (region, owner, local)
            })
            .collect();
        rows.sort_unstable();
        rows.dedup();
        let mut rows = rows.into_iter().peekable();
        let mut effects = WriteEffects::default();
        for region in regions.ids() {
            let span = effects.writes.extend(std::iter::from_fn(|| {
                let (_, owner, local) = rows.next_if(|row| row.0 == region)?;
                Some((owner, local))
            }));
            effects.regions.push(span);
        }
        for (id, sites) in self.inst_sites.iter_enumerated() {
            if !live.contains(id.index()) {
                continue;
            }
            for &(site, _) in &sites.0 {
                self.called(id, site, |callee| {
                    self.body_regions(callee, |region| {
                        let key = (instance_owner(id), site);
                        effects.calls.push((key, (region, instance_owner(callee))));
                    });
                });
            }
        }
        effects.calls.sort_unstable();
        effects.calls.dedup();
        effects
    }
}
