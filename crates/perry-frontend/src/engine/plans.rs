//! Sparse expression and binding decisions in each emitted body.
use super::{
    boundary::Expressions,
    decisions::Instance,
    decisions::SiteEntry,
    types::{
        CaptureOwner, ExprIdx, IdxVec, InstanceId, LocId, LocalIdx, LocalInfo, PlanSpan, Pool,
    },
};
use perry_hir::{ir::Expr, types::FuncId};
use rustc_hash::FxHashMap as HashMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum BodyOwner {
    Initializer,
    Function(FuncId),
}

struct Body {
    sites: PlanSpan,
    instance: InstanceId,
}

#[derive(Default)]
pub(super) struct Decisions {
    bodies: HashMap<BodyOwner, Body>,
    sites: Pool<PlanSpan, (ExprIdx, SiteEntry)>,
}

/// The storage of each location, and what leads a body to the locations that it names.
pub(super) struct Variables {
    pub(super) instances: IdxVec<InstanceId, Instance>,
    pub(super) collapsed: IdxVec<LocalIdx, Option<LocId>>,
    pub(super) storage: HashMap<LocId, super::Storage>,
}

impl Variables {
    pub(super) fn storage(
        &self,
        body: Option<InstanceId>,
        (index, local): (LocalIdx, LocalInfo<'_>),
    ) -> Option<super::Storage> {
        let body = body.map_or(CaptureOwner::None, CaptureOwner::Instance);
        let location =
            super::solve::location(body, &self.instances, local.address, self.collapsed[index])?;
        self.storage.get(&location).copied()
    }
}

impl Decisions {
    pub(super) fn record_body(
        &mut self,
        owner: BodyOwner,
        sites: impl IntoIterator<Item = (ExprIdx, SiteEntry)>,
        instance: InstanceId,
    ) {
        let body = Body {
            sites: self.sites.extend(sites),
            instance,
        };
        self.bodies.insert(owner, body);
    }

    pub(super) fn instance(&self, owner: BodyOwner) -> Option<InstanceId> {
        self.bodies.get(&owner).map(|body| body.instance)
    }

    pub(super) fn site(
        &self,
        expressions: &Expressions<'_>,
        owner: BodyOwner,
        expr: &Expr,
    ) -> Option<SiteEntry> {
        self.site_at(expressions, owner, expressions.index(expr)?)
    }

    pub(super) fn site_at(
        &self,
        expressions: &Expressions<'_>,
        owner: BodyOwner,
        index: ExprIdx,
    ) -> Option<SiteEntry> {
        let source = expressions.source_resolution(index);
        let body = self.bodies.get(&owner)?;
        let sites = &self.sites[body.sites];
        let planned = sites.binary_search_by_key(&index, |&(site, _)| site).ok();
        Some(match planned.and_then(|position| sites.get(position)) {
            Some((_, entry)) => SiteEntry {
                resolution: entry.resolution.or(source),
                ..*entry
            },
            None => SiteEntry {
                resolution: source,
                ..SiteEntry::default()
            },
        })
    }
}
