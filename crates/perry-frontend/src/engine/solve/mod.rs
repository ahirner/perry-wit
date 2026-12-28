//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod access;
mod binding;
mod entries;
mod events;
mod execution;
mod input;
mod kernel;
mod log;
mod member;
mod property;
mod root;
mod scheduling;
mod sites;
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
        BoxedId, Idx, IdxVec, InstanceId, InventoryId, InvocationId, LocId, LocalIdx, Pool,
        TemplateId, Ty, TypeTable,
    },
};
use events::Reader;
use input::ModuleIndex;
use kernel::Kernel;
use perry_hir::types::LocalId;
use perry_input::{Bodies, ClassHome, ClassId, SourceModule, SourceWitness, Witnesses};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;
use property::{Provenance, Value};
pub(crate) use root::ExportRoot;
use root::export_root;
use rustc_hash::FxHashMap as HashMap;
use scheduling::Worklist;

struct Program<'h, 'a> {
    ctx: &'a Context,
    index: ModuleIndex<'h>,
    types: &'a mut TypeTable,
    code: IdxVec<TemplateId, Option<input::Summary>>,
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
    program.close(&mut graph)?;
    let bindings = roots
        .into_iter()
        .map(|w| {
            w.try_map(|decl, target| {
                let root = program.export(&graph, decl, target)?;
                Ok(graph.root(root))
            })
        })
        .collect::<Result<Vec<_>>>()?;
    program.emit(graph, bindings)
}

impl<'h> Program<'h, '_> {
    fn enter(
        &mut self,
        graph: &mut Kernel,
        template: TemplateId,
        parent: Option<InstanceId>,
    ) -> Result<InstanceId> {
        let slot = &mut self.code[template];
        if slot.is_none() {
            *slot = Some(input::Summary::from_hir(
                self.ctx,
                self.types,
                &self.index,
                template,
            )?);
        }
        graph.enter(template, parent, slot.as_ref().unwrap())
    }

    fn close(&mut self, graph: &mut Kernel) -> Result<()> {
        while let Some(activation) = graph.activate() {
            self.evaluate(activation, graph)?;
        }
        Ok(())
    }

    fn evaluate(&mut self, activation: kernel::Activation, graph: &mut Kernel) -> Result<()> {
        let kernel::Activation {
            owner,
            template,
            bound_calls,
        } = activation;
        let calls = self.code[template].as_ref().unwrap().calls.len();
        for i in bound_calls..calls {
            let called = self.code[template].as_ref().unwrap().calls[i].callee;
            let callee = self.enter(graph, called, Some(owner))?;
            let site = &self.code[template].as_ref().unwrap().calls[i];
            graph.connect(owner, callee, site, self.code[called].as_ref().unwrap())?;
        }
        graph.members(owner, self.code[template].as_ref().unwrap(), self.types)
    }

    fn export(
        &self,
        _graph: &Kernel,
        _declaration: &perry_input::ExportDeclaration<'_>,
        _target: perry_input::Target<InstanceId>,
    ) -> Result<kernel::Root> {
        unimplemented!("resolve the WIT declaration against the closed graph")
    }

    fn emit<'r>(
        self,
        _graph: Kernel,
        _bindings: Witnesses<'r, ExportRoot>,
    ) -> Result<crate::LoweredProgram<'r>> {
        unimplemented!("select typed MIR sites from closed facts")
    }
}
