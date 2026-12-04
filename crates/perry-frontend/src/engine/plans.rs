//! Sparse expression and binding decisions in each emitted body.
use super::{
    solve::{SiteEntry, SiteResolution},
    types::{IdxVec, InstanceId, LocalIdx, LocalPlanSpan, Pool},
};
use perry_hir::ir::Expr;
use std::collections::HashMap;

pub(crate) use super::types::ExprIdx;

pub(super) struct SiteRows<V>(pub(super) Vec<(ExprIdx, V)>);

impl<V> Default for SiteRows<V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<V> SiteRows<V> {
    pub(super) fn get(&self, site: ExprIdx) -> Option<&V> {
        lookup(&self.0, site)
    }

    pub(super) fn get_mut(&mut self, site: ExprIdx) -> Option<&mut V> {
        let pos = self.0.binary_search_by_key(&site, |r| r.0).ok()?;
        Some(&mut self.0.get_mut(pos)?.1)
    }

    pub(super) fn entry(&mut self, site: ExprIdx, initial: impl FnOnce() -> V) -> &mut V {
        let pos = self
            .0
            .binary_search_by_key(&site, |r| r.0)
            .unwrap_or_else(|pos| {
                self.0.insert(pos, (site, initial()));
                pos
            });
        &mut self.0[pos].1
    }
    pub(super) fn set(&mut self, site: ExprIdx, value: V)
    where
        V: Copy,
    {
        *self.entry(site, || value) = value;
    }
    pub(super) fn range(&self, sites: std::ops::Range<ExprIdx>) -> &[(ExprIdx, V)] {
        let start = self.0.partition_point(|r| r.0 < sites.start);
        let end = self.0.partition_point(|r| r.0 < sites.end);
        &self.0[start..end]
    }
}

#[derive(Default)]
pub(crate) struct Expressions<'h> {
    pub(super) dispose_aliases: &'h [perry_hir::types::LocalId],
    sites: HashMap<*const Expr, ExprIdx>,
    ids: IdxVec<ExprIdx, ()>,
    pub(super) regex_constants: SiteRows<perry_mir::RegexLiteral>,
    pub(super) symbols: SiteRows<crate::shapes::TypeName>,
    pub(super) static_fields: SiteRows<LocalIdx>,
    pub(super) literals: SiteRows<&'h [perry_hir::ir::ClassField]>,
    pub(super) controls: SiteRows<ExprIdx>,
    pub(super) tuple_positions: SiteRows<usize>,
    pub(super) annotations: SiteRows<super::types::Ty>,
    pub(super) wit_members: SiteRows<crate::wit::BoundMember>,
}

impl<'h> Expressions<'h> {
    pub(crate) fn is_dispose_key(&self, index: &Expr) -> bool {
        crate::hir_compat::is_dispose_symbol(index)
            || matches!(index, Expr::LocalGet(id) if self.dispose_aliases.binary_search(id).is_ok())
    }

    pub(crate) fn tuple_position(&self, index: &Expr) -> Option<usize> {
        crate::hir_compat::tuple_position(index)
            .or_else(|| self.tuple_positions.get(self.index(index)?).copied())
    }

    pub(crate) fn annotation(
        &self,
        expr: &Expr,
    ) -> perry_wit_diagnostics::Result<super::types::Ty> {
        self.index(expr)
            .and_then(|id| self.annotations.get(id).copied())
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing expression type annotation"))
    }
    pub(crate) fn symbol<'a>(
        &self,
        decls: &'a crate::shapes::Declarations<'h>,
        expr: &Expr,
    ) -> Option<&'a crate::shapes::Symbol<'h>> {
        decls.symbol(*self.symbols.get(self.index(expr)?)?)
    }
    pub(crate) fn static_field(&self, expr: &Expr) -> Option<LocalIdx> {
        self.static_fields.get(self.index(expr)?).copied()
    }
    pub(crate) fn literal(&self, expr: &Expr) -> Option<&'h [perry_hir::ir::ClassField]> {
        self.literals.get(self.index(expr)?).copied()
    }

    pub(crate) fn read_file_intrinsic(
        &self,
        args: &[Expr],
    ) -> perry_wit_diagnostics::Result<perry_mir::Intrinsic> {
        let Some(option) = args.get(1) else {
            return Ok(perry_mir::Intrinsic::FsReadBytes);
        };
        let encoding = crate::hir_compat::literal_option(option, self.literal(option), "encoding")
            .unwrap_or(option);
        if matches!(encoding, Expr::String(name) if matches!(name.as_str(), "utf8" | "utf-8" | "UTF-8" | "UTF8"))
        {
            return Ok(perry_mir::Intrinsic::FsReadText);
        }
        Err(perry_wit_diagnostics::Diagnostic::unsupported(
            "readFile supports no options but the 'utf8' encoding yet",
        ))
    }

    pub(crate) fn literal_tag<'e>(&self, expr: &'e Expr) -> Option<&'e str> {
        let tag = match expr {
            Expr::New { args, .. } => {
                args.get(self.literal(expr)?.iter().position(|f| f.name == "tag")?)?
            }
            Expr::Object(fields) => &fields.iter().find(|(name, _)| name == "tag")?.1,
            _ => return None,
        };
        match tag {
            Expr::String(tag) => Some(tag),
            _ => None,
        }
    }

    pub(super) fn end(&self) -> ExprIdx {
        self.ids.next_id()
    }

    pub(super) fn control(&mut self, expr: &Expr) {
        let site = self.register(expr);
        self.controls.entry(site, || self.ids.push(()));
    }
    pub(super) fn register(&mut self, expr: &Expr) -> ExprIdx {
        *self
            .sites
            .entry(std::ptr::from_ref(expr))
            .or_insert_with(|| self.ids.push(()))
    }

    pub(crate) fn wit_member(&self, expr: &Expr) -> Option<crate::wit::BoundMember> {
        self.wit_members.get(self.index(expr)?).copied()
    }

    pub(crate) fn regex<'a>(
        &self,
        ctx: &pliron::context::Context,
        expr: &'a Expr,
    ) -> Option<crate::source::constructors::RegexSource<'a>> {
        use crate::source::constructors::{RegexSource, regexp};
        Some(match expr {
            Expr::RegExp { pattern, flags } => RegexSource::Literal(
                perry_mir::RegexLiteral::intern(ctx, pattern.clone(), flags.clone()),
            ),
            _ => RegexSource::Constructor(
                regexp(expr)?,
                self.index(expr)
                    .and_then(|id| self.regex_constants.get(id))
                    .copied(),
            ),
        })
    }

    pub(super) fn index(&self, expr: &Expr) -> Option<ExprIdx> {
        self.sites.get(&std::ptr::from_ref(expr)).copied()
    }
}

#[derive(Default)]
pub(super) struct Decisions {
    pub(super) bindings: IdxVec<InstanceId, LocalPlanSpan>,
    pub(super) locals: Pool<LocalPlanSpan, (LocalIdx, super::Storage)>,
}

pub(super) fn lookup<K: Ord, V>(rows: &[(K, V)], key: K) -> Option<&V> {
    let pos = rows.binary_search_by(|r| r.0.cmp(&key)).ok()?;
    rows.get(pos).map(|r| &r.1)
}

impl super::solve::Solved<'_> {
    pub(super) fn site_at(&self, owner: InstanceId, index: ExprIdx) -> SiteEntry {
        let mut entry = self.state.inst_sites[owner]
            .get(index)
            .copied()
            .unwrap_or_default();
        if matches!(entry.resolution, Some(SiteResolution::Cell(_))) {
            entry.resolution = None;
        }
        entry
    }
}

impl Decisions {
    pub(super) fn storage(&self, owner: InstanceId, id: LocalIdx) -> Option<super::Storage> {
        lookup(&self.locals[self.bindings[owner]], id).copied()
    }
}
