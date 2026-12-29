//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod agenda;
mod arguments;
mod body;
mod dependencies;
mod entries;
mod events;
mod fact;
mod index;
mod input;
mod kernel;
mod log;
mod member;
mod postings;
mod projection;
mod property;
mod root;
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

use super::relation::Slot;
use super::types::{Idx, InstanceId, InvocationId, LocalIdx, TemplateId, Ty, TypeTable};
use events::Reader;
use input::ModuleIndex;
use kernel::Kernel;
use perry_hir::types::LocalId;
use perry_input::{Bodies, ClassId, SourceModule, SourceWitness, Witnesses};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;
use property::{Provenance, Value};
use root::{Contract, FramePlan};
use rustc_hash::FxHashMap as HashMap;

enum Closed<'a, 'r> {
    Specialized(
        &'a Kernel,
        Witnesses<'r, perry_input::Target<InstanceId>>,
        Vec<FramePlan>,
    ),
    Guarded(Witnesses<'r, perry_input::Target<TemplateId>>),
}

struct Program<'h, 'a> {
    ctx: &'a Context,
    index: ModuleIndex<'h>,
    types: &'a mut TypeTable,
    code: Vec<body::Summary>,
}

impl<'h, 'a> Program<'h, 'a> {
    fn new(ctx: &'a Context, bodies: &'h Bodies, types: &'a mut TypeTable) -> Self {
        let index = ModuleIndex::new(bodies);
        Self {
            ctx,
            code: Vec::new(),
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
    let mut types = TypeTable::new(ctx);
    let mut program = Program::new(ctx, &source.bodies, &mut types);
    let mut graph = Kernel::default();
    let roots = program.seed(&mut graph, witnesses, resources)?;
    let closed = match program.close(&mut graph)? {
        kernel::Closure::Guarded => Closed::Guarded(graph.guarded_roots(roots)?),
        kernel::Closure::Specialized(results) => Closed::Specialized(&graph, roots, results),
    };
    program.emit(closed)
}

impl<'h> Program<'h, '_> {
    fn close(&self, graph: &mut Kernel) -> Result<kernel::Closure> {
        let free = &self.index.capture_free;
        let mut layouts = super::layout::Layouts::new(self.ctx, self.types, free);
        graph
            .close(&self.code, self.types, free, |layout| {
                layouts.resolve(layout)
            })?
            .ok_or_else(|| Diagnostic::internal("invalid direct call graph"))
    }

    fn enter(&mut self, graph: &mut Kernel, template: TemplateId) -> Result<InstanceId> {
        while let Some(view) = self.index.pending(self.code.len()) {
            self.code.push(input::summarize(
                self.ctx,
                self.types,
                &mut self.index,
                view,
            )?);
        }
        Ok(graph.frames.allocate(template))
    }

    fn emit<'r>(self, _closed: Closed<'_, 'r>) -> Result<crate::LoweredProgram<'r>> {
        unimplemented!("select typed MIR sites from closed facts")
    }
}
