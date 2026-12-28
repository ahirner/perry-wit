//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod binding;
mod events;
mod ir;
mod kernel;
mod log;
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
    source::{ClassHome, SourceModule},
};
use events::{DynamicSource, Reader};
pub(crate) use ir::*;
use kernel::Kernel;
pub(super) use output::TemplateUse;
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

pub(crate) fn attach_inst_chain(
    instances: &IdxVec<InstanceId, Instance>,
    index: &ModuleIndex<'_>,
    locations: &crate::hir_compat::Locations<'_>,
    mut err: Diagnostic,
    mut cursor: InstanceId,
) -> Diagnostic {
    for _ in 0..16 {
        let Some(inst) = instances.get(cursor) else {
            break;
        };
        if inst.template == TemplateId::INIT {
            break;
        }
        if hir_compat::has_source_offset(inst.call_byte_offset) {
            let msg = format!(
                "while instantiating '{}'",
                index.view(inst.template).display_name(locations)
            );
            err = match locations.call_span(inst.call_byte_offset) {
                Some(span) => err.with_spanned_note(span, msg),
                None => err.with_note(msg),
            };
        }
        let Some(next) = inst.caller else { break };
        cursor = next;
    }
    err
}

struct Program<'h, 'a> {
    ctx: &'a Context,
    hir: &'h SourceModule<'h>,
    index: &'a ModuleIndex<'h>,
    decls: &'a Declarations<'a>,
    types: &'a mut TypeTable,
}

pub(crate) fn solve<'h, 'r: 'h>(
    ctx: &Context,
    hir: &'h SourceModule<'h>,
    (witnesses, resources): (Vec<SourceWitness<'r>>, hir_compat::ResourceClasses<ClassId>),
    index: &ModuleIndex<'h>,
    decls: &Declarations,
    types: &mut TypeTable,
) -> Result<(Solved, Witnesses<'r, ExportRoot>)> {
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
                    index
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
            graph.apply(effects);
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
    Ok((program.materialize(graph)?, bindings))
}

impl Program<'_, '_> {
    fn seed(
        &mut self,
        _graph: &mut Kernel,
        _init: TemplateId,
        _roots: &Witnesses<'_, hir_compat::Target<TemplateId>>,
        _resources: hir_compat::ResourceClasses<ClassId>,
    ) -> Result<()> {
        unimplemented!("bind HIR and WIT inputs to relation seeds")
    }

    fn evaluate(&mut self, _reader: Reader, _graph: &mut Kernel) -> Result<kernel::Effects<'_>> {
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

    fn materialize(self, _graph: Kernel) -> Result<Solved> {
        unimplemented!("select typed MIR sites from closed facts")
    }
}
