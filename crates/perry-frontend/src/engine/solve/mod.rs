//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod binding;
mod events;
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
mod storage_tests;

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
    program.seed(&mut graph, TemplateId::INIT, &roots, resources)?;
    let mut wave = std::collections::VecDeque::new();
    while !graph.ready.is_empty() {
        graph.ready.drain(&mut wave);
        for reader in wave.drain(..) {
            let effects = program.evaluate(reader, &mut graph)?;
            if !graph
                .rows
                .apply(effects, &mut graph.readers, &mut graph.ready)
            {
                return Err(Diagnostic::internal("effect refers to a missing register"));
            }
            graph.readers.finish_evaluation();
        }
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
    program.emit(graph, bindings)
}

impl<'h> Program<'h, '_> {
    fn seed(
        &mut self,
        _graph: &mut Kernel,
        _init: TemplateId,
        _roots: &Witnesses<'_, hir_compat::Target<TemplateId>>,
        _resources: hir_compat::ResourceClasses<ClassId>,
    ) -> Result<()> {
        unimplemented!("bind HIR and WIT inputs to relation seeds")
    }

    fn evaluate(&mut self, _reader: Reader, _graph: &mut Kernel) -> Result<transfer::Effects<'_>> {
        unimplemented!("emit HIR operations and call bindings")
    }

    fn export(
        &self,
        _graph: &Kernel,
        _declaration: &hir_compat::ExportDeclaration<'_>,
        _target: hir_compat::Target<TemplateId>,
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
