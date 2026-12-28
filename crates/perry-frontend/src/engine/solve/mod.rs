//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod binding;
mod entries;
mod events;
mod input;
mod ir;
mod kernel;
mod log;
mod member;
mod origins;
mod output;
mod property;
mod protocol;
mod root;
mod runtime;
mod scheduling;
mod sites;
mod subscriptions;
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
    boundary::{Home, Homes, ModuleIndex},
    types::{
        BoxedId, ClassId, Idx, IdxVec, InstanceId, InventoryId, InvocationId, LocId, LocalIdx,
        Pool, TemplateId, Ty, TypeTable,
    },
};
use crate::{
    hir_compat::{self, SourceWitness, Witnesses},
    narrowing::{Delivery, Execution},
    shapes::Declarations,
    source::{Bodies, ClassHome},
};
use events::{DynamicSource, Reader};
pub(crate) use ir::*;
use kernel::Kernel;
pub(crate) use output::{ExceptionDisplays, ProgramFlags};
use perry_hir::types::LocalId;
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;
use property::{Provenance, Value};
pub(crate) use protocol::{IteratorTargets, Runtime};
pub(crate) use root::ExportRoot;
use root::export_root;
pub(crate) use runtime::GeneratedCalls;
use rustc_hash::FxHashMap as HashMap;
use scheduling::Worklist;
pub(crate) use sites::Invocation;
pub(super) use sites::PropertyCall;

struct Program<'h, 'a> {
    ctx: &'a Context,
    hir: &'h Bodies,
    index: ModuleIndex<'h>,
    decls: &'a Declarations<'a>,
    types: &'a mut TypeTable,
    code: IdxVec<TemplateId, Option<input::Summary>>,
}

pub(crate) fn specialize<'h, 'r: 'h>(
    ctx: &Context,
    hir: &'h Bodies,
    (witnesses, resources): (Vec<SourceWitness<'r>>, hir_compat::ResourceClasses<ClassId>),
    index: ModuleIndex<'h>,
    decls: &Declarations,
    types: &mut TypeTable,
) -> Result<(
    super::Specialization<'h>,
    Witnesses<'r, perry_hir::types::FuncId>,
)> {
    let mut program = Program {
        ctx,
        hir,
        code: index.views.map(|_| None),
        index,
        decls,
        types,
    };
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
                &mut self.index,
                template,
            )?);
        }
        graph.enter(template, parent, slot.as_ref().unwrap())
    }

    fn close(&mut self, graph: &mut Kernel) -> Result<()> {
        let mut wave = std::collections::VecDeque::new();
        while !graph.ready.is_empty() {
            graph.ready.drain(&mut wave);
            for reader in wave.drain(..) {
                self.evaluate(reader, graph)?;
                graph.readers.finish_evaluation();
            }
        }
        Ok(())
    }

    fn evaluate(&mut self, reader: Reader, graph: &mut Kernel) -> Result<()> {
        let Reader::Body(owner) = reader else {
            unimplemented!("activate a captured callback")
        };
        let template = graph.frames[owner].template;
        let calls = self.code[template].as_ref().unwrap().calls.len();
        for i in graph.frames[owner].calls.len()..calls {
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
        _declaration: &hir_compat::ExportDeclaration<'_>,
        _target: hir_compat::Target<InstanceId>,
    ) -> Result<kernel::Root> {
        unimplemented!("resolve the WIT declaration against the closed graph")
    }

    fn emit<'r>(
        self,
        _graph: Kernel,
        _bindings: Witnesses<'r, ExportRoot>,
    ) -> Result<(
        super::Specialization<'h>,
        Witnesses<'r, perry_hir::types::FuncId>,
    )> {
        unimplemented!("select typed MIR sites from closed facts")
    }
}
