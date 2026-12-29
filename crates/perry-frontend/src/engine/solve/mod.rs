//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod agenda;
mod arguments;
mod arithmetic;
mod bindings;
mod body;
mod dependencies;
mod emit;
mod entries;
mod fact;
mod index;
mod input;
mod issue;
mod kernel;
mod lexical;
mod log;
mod member;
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

use super::HashMap;
use super::relation::{InstanceId, Slot};
use super::types::{Idx, LocalIdx, TemplateId, Ty, TypeTable};
use input::ModuleIndex;
#[cfg(test)]
use kernel::Kernel;
use perry_hir::types::LocalId;
use perry_input::{Bodies, ClassId, SourceModule, SourceWitness};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;
use property::{Provenance, Value};
use root::{Contract, FramePlan};
use specialize::Frames;
use transfer::Reader;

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
    let mut graph = Frames::default();
    let roots = program.seed(&mut graph, witnesses, resources)?;
    let layouts = super::layout::Layouts::new(program.ctx);
    let (frames, outcome) = kernel::seal(graph, &program.code, program.types, layouts)?
        .ok_or_else(|| Diagnostic::internal("invalid direct call graph"))?;
    let plans = match outcome {
        kernel::Closure::Guarded => unimplemented!("emit widened recursive components"),
        kernel::Closure::Specialized(plans) => plans,
    };
    let Program { index, code, .. } = program;
    let dispatch = agenda::Dispatch {
        frames: &frames,
        code: &code,
        types: &types,
    };
    emit::module(ctx, dispatch, &plans, &index, roots)
}

impl<'h> Program<'h, '_> {
    #[cfg(test)]
    fn inspect(&self, graph: &mut Kernel) -> Result<kernel::Closure> {
        let layouts = super::layout::Layouts::new(self.ctx);
        graph
            .inspect(&self.code, self.types, layouts)?
            .ok_or_else(|| Diagnostic::internal("invalid direct call graph"))
    }

    fn enter(&mut self, graph: &mut Frames, template: TemplateId) -> Result<InstanceId> {
        while let Some(body) = self.index.next(self.ctx, self.types, self.code.len())? {
            self.code.push(body);
        }
        Ok(graph.allocate(template))
    }
}
