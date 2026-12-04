//! Local writes in lexical regions and their selected callees.
use super::*;
use crate::engine::BodyOwner;
use crate::engine::types::{RegionId, WriteSpan};
use std::collections::HashSet;

type Site = (Option<InstanceId>, RegionId);

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Write {
    Local(LocalId),
    Properties,
    Reentry,
}

impl Write {
    pub(crate) fn invalidate(
        self,
        guards: &mut crate::narrowing::Guards,
        locals: &crate::hir_compat::Locals,
    ) {
        match self {
            Self::Local(id) => guards.assign(id),
            Self::Properties => guards.write_property(),
            Self::Reentry => guards.reenter(locals),
        }
    }
}

pub(crate) enum CallWrites {
    Body(InstanceId),
    Invalidates(Write),
    None,
}

impl SiteEntry {
    pub(crate) fn call_writes(
        &self,
        expr: Option<&Expr>,
        expressions: &super::super::plans::Expressions,
    ) -> CallWrites {
        use SiteResolution::*;
        match self.resolution {
            Some(Call(call)) => match call.callee() {
                Some(FunctionTarget::Direct(id) | FunctionTarget::Closure(id)) => {
                    CallWrites::Body(id)
                }
                Some(_) => CallWrites::Invalidates(Write::Reentry),
                None => CallWrites::None,
            },
            Some(ReadMember(id) | WriteMember(id) | Callback { target: id }) => {
                CallWrites::Body(id)
            }
            Some(
                DynamicMember(_)
                | UpdateMember { .. }
                | ResourceCall(_)
                | ClassNew(_)
                | PromiseNew { .. },
            ) => CallWrites::Invalidates(Write::Reentry),
            _ if expr.is_some_and(|expr| {
                crate::source::SourceCall::of(expr).is_some()
                    || matches!(expr, Expr::New { .. })
                        && matches!(
                            expressions.wit_member(expr),
                            Some(crate::wit::BoundMember::Static(_))
                        )
                    || matches!(expr, Expr::Await(..) | Expr::ReflectSet { .. })
                    || crate::hir_compat::super_method(expr).is_some()
            }) =>
            {
                CallWrites::Invalidates(Write::Reentry)
            }
            _ if expr.is_some_and(crate::narrowing::writes_property) => {
                CallWrites::Invalidates(Write::Properties)
            }
            _ => CallWrites::None,
        }
    }
}

/// Locals that the code of each region assigns, directly or in a selected callee, by the body
/// that runs it.
#[derive(Default)]
pub(crate) struct WriteEffects {
    regions: IdxVec<RegionId, WriteSpan>,
    writes: Pool<WriteSpan, (BodyOwner, Write)>,
}

impl WriteEffects {
    pub(crate) fn locals(
        &self,
        region: RegionId,
        owner: BodyOwner,
    ) -> impl Iterator<Item = Write> + '_ {
        let rows = &self.writes[self.regions[region]];
        let start = rows.partition_point(|row| row.0 < owner);
        rows.iter()
            .skip(start)
            .take_while(move |row| row.0 == owner)
            .map(|row| row.1)
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn invalidate_call(&self, s: &mut EvalState<'h>, expr: &'h Expr) {
        if s.guards.depth() == 0 {
            return;
        }
        let entry = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.inst_sites[s.inst].get(i))
            .copied()
            .unwrap_or_default();
        match entry.call_writes(Some(expr), &self.index.expressions) {
            CallWrites::None => {}
            CallWrites::Invalidates(write) => write.invalidate(&mut s.guards, &self.index.locals),
            CallWrites::Body(id) => {
                let view = self.index.view(self.instances[id].template);
                self.invalidate_region(
                    &mut s.guards,
                    id,
                    view.body,
                    view.params.iter().filter_map(|p| p.default.as_ref()),
                );
            }
        }
    }

    pub(super) fn invalidate_writes(
        &self,
        s: &mut EvalState<'h>,
        body: &'h [Stmt],
        expressions: impl IntoIterator<Item = &'h Expr>,
    ) {
        self.invalidate_region(&mut s.guards, s.inst, body, expressions);
    }

    fn invalidate_region(
        &self,
        guards: &mut crate::narrowing::Guards<'h>,
        owner: InstanceId,
        body: &'h [Stmt],
        expressions: impl IntoIterator<Item = &'h Expr>,
    ) {
        if guards.depth() == 0 {
            return;
        }
        let index = self.index;
        let mut pending = Vec::new();
        index
            .regions
            .of(&index.expressions, body, expressions, &mut |region| {
                pending.push((Some(owner), region))
            });
        let mut visited = HashSet::new();
        while let Some(site) = pending.pop() {
            if visited.insert(site) {
                self.visit_writes(
                    site,
                    |write| write.invalidate(guards, &index.locals),
                    |callee| pending.push(callee),
                );
            }
        }
    }

    fn visit_writes(
        &self,
        (owner, region): Site,
        mut write: impl FnMut(Write),
        mut call: impl FnMut(Site),
    ) {
        let index = self.index;
        let indexed = &index.source_regions[region];
        let events = &index.events;
        let boundary = |site| events.partition_point(|&(key, _)| key < (indexed.template, site));
        for &((_, site), expr) in
            &events[boundary(indexed.sites.start)..boundary(indexed.sites.end)]
        {
            match expr {
                Expr::LocalSet(id, _) | Expr::Update { id, .. } => write(Write::Local(*id)),
                _ => {
                    let entry = owner
                        .and_then(|id| self.inst_sites[id].get(site))
                        .copied()
                        .unwrap_or_default();
                    if let CallWrites::Invalidates(effect) =
                        entry.call_writes(Some(expr), &self.index.expressions)
                    {
                        write(effect);
                    }
                }
            }
        }
        if let Some(inst) = owner {
            for (_, entry) in self.inst_sites[inst].range(indexed.sites.clone()) {
                match entry.call_writes(None, &index.expressions) {
                    CallWrites::None => {}
                    CallWrites::Invalidates(effect) => write(effect),
                    CallWrites::Body(id) => {
                        let view = index.view(self.instances[id].template);
                        index.regions.of(
                            &index.expressions,
                            view.body,
                            view.params.iter().filter_map(|p| p.default.as_ref()),
                            &mut |region| call((Some(id), region)),
                        );
                    }
                }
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
        let mut rows: Vec<_> = seen
            .into_iter()
            .map(|((id, region), local)| {
                let owner = match id {
                    Some(id) if id == init => BodyOwner::Initializer,
                    Some(id) => BodyOwner::Function(self.instances[id].emitted_func_id),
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
        effects
    }
}
