//! HIR identities, source bindings and expression metadata, shared by every activation.
use crate::engine::{
    decisions::{SiteResolution, SiteRows},
    types::{DeclaredId, ExprIdx, IdxVec, LocalIdx},
};
use perry_hir::ir::{ClassField, Expr, Stmt};
use rustc_hash::FxHashMap as HashMap;
#[derive(Clone, Copy)]
enum SourcePlan {
    LowerHir,
    Resolved(DeclaredId),
}

#[derive(Default)]
pub(crate) struct Expressions<'h> {
    pub(in crate::engine) write_ranges: HashMap<*const Stmt, std::ops::Range<ExprIdx>>,
    dispose_aliases: &'h [perry_hir::types::LocalId],
    sites: HashMap<*const Expr, ExprIdx>,
    declared: IdxVec<DeclaredId, SiteResolution>,
    source: IdxVec<ExprIdx, SourcePlan>,
    symbols: SiteRows<crate::shapes::TypeName>,
    static_fields: SiteRows<(LocalIdx, &'h ClassField)>,
    literals: SiteRows<&'h [ClassField]>,
    pub(in crate::engine) controls: SiteRows<ExprIdx>,
    settled: SiteRows<&'h perry_hir::types::Type>,
}

impl<'h> Expressions<'h> {
    pub(super) fn with_dispose_aliases(dispose_aliases: &'h [perry_hir::types::LocalId]) -> Self {
        Self {
            dispose_aliases,
            ..Default::default()
        }
    }
    pub(super) fn bind_name(&mut self, site: ExprIdx, name: crate::shapes::TypeName) {
        self.symbols.insert(site, name);
    }
    pub(super) fn object_literal(&mut self, site: ExprIdx, fields: &'h [ClassField]) {
        self.literals.insert(site, fields);
    }
    pub(super) fn bind_static(&mut self, site: ExprIdx, binding: (LocalIdx, &'h ClassField)) {
        self.static_fields.insert(site, binding);
    }
    pub(super) fn declare_promise(
        &mut self,
        site: ExprIdx,
        argument: Option<&'h perry_hir::types::Type>,
    ) {
        if let Some(ty) = argument {
            self.settled.insert(site, ty);
        }
    }
    pub(in crate::engine) fn promise_argument(
        &self,
        site: ExprIdx,
    ) -> Option<&'h perry_hir::types::Type> {
        self.settled.get(&site).copied()
    }
    pub(super) fn write_range(&mut self, stmt: &Stmt, start: ExprIdx, end: ExprIdx) {
        if start != end {
            self.write_ranges.insert(stmt, start..end);
        }
    }

    pub(crate) fn is_dispose_key(&self, index: &Expr) -> bool {
        crate::hir_compat::is_dispose_symbol(index)
            || matches!(index, Expr::LocalGet(id) if self.dispose_aliases.binary_search(id).is_ok())
    }

    pub(crate) fn symbol<'a>(
        &self,
        decls: &'a crate::shapes::Declarations<'h>,
        expr: &Expr,
    ) -> Option<&'a crate::shapes::Symbol<'h>> {
        decls.symbol(*self.symbols.get(&self.index(expr)?)?)
    }
    pub(crate) fn static_field(&self, expr: &Expr) -> Option<(LocalIdx, Option<&'h ClassField>)> {
        let &(local, field) = self.static_fields.get(&self.index(expr)?)?;
        // A static definition and a later assignment have the same HIR opcode.
        let definition = matches!(expr, Expr::StaticFieldSet { byte_offset, .. } if *byte_offset == field.byte_offset);
        Some((local, definition.then_some(field)))
    }
    pub(crate) fn object_fields<'s>(
        &self,
        expr: &'s Expr,
    ) -> Option<impl Iterator<Item = (&'s str, &'s Expr)> + Clone + use<'s>>
    where
        'h: 's,
    {
        crate::hir_compat::object_literal_pairs(expr, self.literal(expr))
    }
    pub(crate) fn literal(&self, expr: &Expr) -> Option<&'h [ClassField]> {
        self.literals.get(&self.index(expr)?).copied()
    }

    pub(in crate::engine) fn end(&self) -> ExprIdx {
        self.source.next_id()
    }

    pub(in crate::engine) fn control(&mut self, expr: &Expr) {
        let site = self.register(expr);
        self.controls
            .entry(site)
            .or_insert_with(|| self.source.push(SourcePlan::LowerHir));
    }
    pub(in crate::engine) fn register(&mut self, expr: &Expr) -> ExprIdx {
        *self
            .sites
            .entry(std::ptr::from_ref(expr))
            .or_insert_with(|| self.source.push(SourcePlan::LowerHir))
    }

    pub(in crate::engine) fn declare(&mut self, site: ExprIdx, value: SiteResolution) {
        match self.source[site] {
            SourcePlan::Resolved(id) => self.declared[id] = value,
            SourcePlan::LowerHir => {
                self.source[site] = SourcePlan::Resolved(self.declared.push(value))
            }
        }
    }
    pub(in crate::engine) fn source_resolution(&self, site: ExprIdx) -> Option<SiteResolution> {
        match self.source[site] {
            SourcePlan::Resolved(id) => Some(self.declared[id]),
            SourcePlan::LowerHir => None,
        }
    }
    pub(in crate::engine) fn declared(&self, expr: &Expr) -> Option<SiteResolution> {
        self.source_resolution(self.index(expr)?)
    }

    pub(crate) fn index(&self, expr: &Expr) -> Option<ExprIdx> {
        self.sites.get(&std::ptr::from_ref(expr)).copied()
    }
}
