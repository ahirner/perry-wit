//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod access;
mod agenda;
mod body;
mod entries;
mod events;
mod execution;
mod fact;
mod input;
mod kernel;
mod log;
mod member;
mod projection;
mod property;
mod root;
mod scheduling;
mod sharing;
mod specialize;
mod transfer;

#[cfg(test)]
mod call_tests;
#[cfg(test)]
mod origin_tests;
#[cfg(test)]
mod storage_tests;
#[cfg(test)]
mod tests;

use super::{
    BitSet,
    types::{
        Idx, IdxVec, InstanceId, InventoryId, InvocationId, LocalIdx, TemplateId, Ty, TypeTable,
    },
};
use events::Reader;
use input::ModuleIndex;
use kernel::Kernel;
use perry_hir::types::LocalId;
use perry_input::{Bodies, ClassId, SourceModule, SourceWitness, Witnesses};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;
use property::{Provenance, Value};
pub(crate) use root::ExportRoot;
use root::export_root;
use rustc_hash::FxHashMap as HashMap;
use scheduling::Worklist;

enum Closed<'a, 'r> {
    Specialized(&'a Kernel, Witnesses<'r, ExportRoot>),
    Guarded(Witnesses<'r, perry_input::Target<TemplateId>>),
}

struct Program<'h, 'a> {
    ctx: &'a Context,
    index: ModuleIndex<'h>,
    types: &'a mut TypeTable,
    code: IdxVec<TemplateId, Option<body::Summary>>,
}

impl<'h, 'a> Program<'h, 'a> {
    fn new(ctx: &'a Context, bodies: &'h Bodies, types: &'a mut TypeTable) -> Self {
        let index = ModuleIndex::new(bodies);
        Self {
            ctx,
            code: index.empty_bodies(),
            index,
            types,
        }
    }
}

pub(crate) fn analyze<'r>(
    ctx: &mut Context,
    source: SourceModule<'_>,
    witnesses: Vec<SourceWitness<'r>>,
) -> Result<crate::LoweredProgram<'r>> {
    let resources = source.resources;
    let mut types = TypeTable::new();
    let mut program = Program::new(ctx, &source.bodies, &mut types);
    let mut graph = Kernel::default();
    let roots = witnesses
        .into_iter()
        .map(|w| {
            w.try_map(|_, target| {
                target.try_map(|id| {
                    program
                        .index
                        .template_of_func(id)
                        .ok_or_else(|| Diagnostic::internal("missing export template"))
                })
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let roots = program.seed(&mut graph, TemplateId::INIT, roots, resources)?;
    if let kernel::Closure::Guarded = graph
        .close(&program.code, program.types)
        .ok_or_else(|| Diagnostic::internal("invalid direct call graph"))?
    {
        let roots_by_id = &graph.frames.items;
        let entries = roots
            .into_iter()
            .map(|w| w.try_map(|_, target| target.try_map(|id| Ok(roots_by_id[id].template))))
            .collect::<Result<_>>()?;
        return program.emit(Closed::Guarded(entries));
    }
    let bindings = roots
        .into_iter()
        .map(|w| {
            w.try_map(|decl, target| {
                let root = program.export(&graph, decl, target)?;
                Ok(graph.root(root))
            })
        })
        .collect::<Result<Vec<_>>>()?;
    program.emit(Closed::Specialized(&graph, bindings))
}

impl<'h> Program<'h, '_> {
    fn enter(&mut self, graph: &mut Kernel, template: TemplateId) -> Result<InstanceId> {
        let mut pending = vec![template];
        while let Some(id) = pending.pop() {
            if self.code[id].is_some() {
                continue;
            }
            let body = input::summarize(self.ctx, self.types, &self.index, id)?;
            pending.extend(body.calls.iter().map(|call| call.callee));
            self.code[id] = Some(body);
        }
        graph
            .enter(template, self.code[template].as_ref().unwrap(), self.types)
            .ok_or_else(|| Diagnostic::internal("missing HIR register"))
    }

    fn export(
        &self,
        _graph: &Kernel,
        _declaration: &perry_input::ExportDeclaration<'_>,
        _target: perry_input::Target<InstanceId>,
    ) -> Result<entries::Root> {
        unimplemented!("resolve the WIT declaration against the closed graph")
    }

    fn emit<'r>(self, _closed: Closed<'_, 'r>) -> Result<crate::LoweredProgram<'r>> {
        unimplemented!("select typed MIR sites from closed facts")
    }
}
