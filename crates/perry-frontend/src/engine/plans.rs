//! Sparse expression and binding decisions in each emitted body.
use super::{
    solve::{Instance, SiteEntry, SiteResolution, Solved},
    types::{
        CaptureOwner, DeclaredId, Idx, IdxVec, InstanceId, LocId, LocalIdx, LocalInfo, PlanSpan,
        Pool,
    },
};
use perry_hir::{
    ir::{ClassField, Expr, Stmt},
    types::FuncId,
};
use rustc_hash::FxHashMap as HashMap;

pub(crate) use super::types::ExprIdx;
mod rows;
pub(crate) use rows::SiteRows;

#[derive(Clone, Copy)]
enum SourcePlan {
    LowerHir,
    Resolved(DeclaredId),
}

#[derive(Default)]
pub(crate) struct Expressions<'h> {
    pub(super) write_ranges: HashMap<*const Stmt, std::ops::Range<ExprIdx>>,
    pub(super) dispose_aliases: &'h [perry_hir::types::LocalId],
    sites: HashMap<*const Expr, ExprIdx>,
    declared: IdxVec<DeclaredId, SiteResolution>,
    source: IdxVec<ExprIdx, SourcePlan>,
    pub(super) symbols: SiteRows<crate::shapes::TypeName>,
    pub(super) static_fields: SiteRows<(LocalIdx, &'h ClassField)>,
    pub(super) literals: SiteRows<&'h [ClassField]>,
    pub(super) controls: SiteRows<ExprIdx>,
    pub(super) settled: SiteRows<&'h perry_hir::types::Type>,
    pub(super) present_receivers: super::BitSet,
}

impl<'h> Expressions<'h> {
    pub(super) fn write_range(&mut self, stmt: &Stmt, start: ExprIdx, end: ExprIdx) {
        if start != end {
            self.write_ranges.insert(stmt, start..end);
        }
    }

    pub(crate) fn is_dispose_key(&self, index: &Expr) -> bool {
        crate::hir_compat::is_dispose_symbol(index)
            || matches!(index, Expr::LocalGet(id) if self.dispose_aliases.binary_search(id).is_ok())
    }

    pub(crate) fn declares_present_receiver(&self, expr: &Expr) -> bool {
        crate::hir_compat::member(expr)
            .and_then(|(object, _)| self.index(object))
            .is_some_and(|site| self.present_receivers.contains(site.index()))
    }

    pub(crate) fn symbol<'a>(
        &self,
        decls: &'a crate::shapes::Declarations<'h>,
        expr: &Expr,
    ) -> Option<&'a crate::shapes::Symbol<'h>> {
        decls.symbol(*self.symbols.get(self.index(expr)?)?)
    }
    pub(crate) fn static_field(&self, expr: &Expr) -> Option<(LocalIdx, Option<&'h ClassField>)> {
        let &(local, field) = self.static_fields.get(self.index(expr)?)?;
        // A static definition and a later assignment have the same HIR opcode.
        let definition = matches!(expr, Expr::StaticFieldSet { byte_offset, .. } if *byte_offset == field.byte_offset);
        Some((local, definition.then_some(field)))
    }
    pub(crate) fn object_fields<'s>(
        &self,
        expr: &'s Expr,
    ) -> Option<impl Iterator<Item = (&'s str, &'s Expr)> + use<'s>>
    where
        'h: 's,
    {
        crate::hir_compat::object_literal_pairs(expr, self.literal(expr))
    }
    pub(crate) fn literal(&self, expr: &Expr) -> Option<&'h [ClassField]> {
        self.literals.get(self.index(expr)?).copied()
    }

    pub(super) fn end(&self) -> ExprIdx {
        self.source.next_id()
    }

    pub(super) fn control(&mut self, expr: &Expr) {
        let site = self.register(expr);
        self.controls
            .entry(site, || self.source.push(SourcePlan::LowerHir));
    }
    pub(super) fn register(&mut self, expr: &Expr) -> ExprIdx {
        *self
            .sites
            .entry(std::ptr::from_ref(expr))
            .or_insert_with(|| self.source.push(SourcePlan::LowerHir))
    }

    pub(super) fn declare(&mut self, site: ExprIdx, value: SiteResolution) {
        match self.source[site] {
            SourcePlan::Resolved(id) => self.declared[id] = value,
            SourcePlan::LowerHir => {
                self.source[site] = SourcePlan::Resolved(self.declared.push(value))
            }
        }
    }
    fn source_resolution(&self, site: ExprIdx) -> Option<SiteResolution> {
        match self.source[site] {
            SourcePlan::Resolved(id) => Some(self.declared[id]),
            SourcePlan::LowerHir => None,
        }
    }
    pub(super) fn declared(&self, expr: &Expr) -> Option<SiteResolution> {
        self.source_resolution(self.index(expr)?)
    }

    pub(crate) fn index(&self, expr: &Expr) -> Option<ExprIdx> {
        self.sites.get(&std::ptr::from_ref(expr)).copied()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum BodyOwner {
    Initializer,
    Function(FuncId),
}

impl Solved {
    pub(super) fn body_owner(&self, instance: InstanceId) -> BodyOwner {
        if instance == self.init_inst {
            BodyOwner::Initializer
        } else {
            BodyOwner::Function(self.instances[instance].emitted_func_id)
        }
    }
}

struct Body {
    sites: PlanSpan,
    instance: InstanceId,
}

#[derive(Default)]
pub(super) struct Decisions<'h> {
    pub(super) expressions: Expressions<'h>,
    bodies: HashMap<BodyOwner, Body>,
    sites: Pool<PlanSpan, (ExprIdx, SiteEntry)>,
}

pub(super) fn lookup<K: Ord, V>(rows: &[(K, V)], key: K) -> Option<&V> {
    let pos = rows.binary_search_by(|r| r.0.cmp(&key)).ok()?;
    rows.get(pos).map(|r| &r.1)
}

/// The storage of each location, and what leads a body to the locations that it names.
#[derive(Default)]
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
        let location = (body.home(local.owner, &self.instances)).location(
            &self.instances,
            local,
            self.collapsed[index],
        )?;
        self.storage.get(&location).copied()
    }
}

impl Decisions<'_> {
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

    pub(super) fn site(&self, owner: BodyOwner, expr: &Expr) -> Option<SiteEntry> {
        self.site_at(owner, self.expressions.index(expr)?)
    }

    pub(super) fn site_at(&self, owner: BodyOwner, index: ExprIdx) -> Option<SiteEntry> {
        let source = self.expressions.source_resolution(index);
        let body = self.bodies.get(&owner)?;
        Some(match lookup(&self.sites[body.sites], index) {
            Some(entry) => SiteEntry {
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
