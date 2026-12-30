//! Solve directed HIR effects before materializing typed MIR sites and WIT roots.
mod agenda;
mod arguments;
mod arithmetic;
mod bindings;
mod body;
mod contexts;
mod dependencies;
mod dispatch;
mod emit;
mod entries;
mod fact;
mod index;
mod input;
mod instances;
mod issue;
mod kernel;
mod lexical;
mod log;
mod member;
mod packet;
mod projection;
mod property;
mod root;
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
use instances::Frames;
use kernel::Kernel;
use perry_hir::types::LocalId;
use perry_input::{Bodies, ClassId, SourceModule, SourceWitness};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;
use property::{Provenance, Value};
use root::{Contract, FramePlan};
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
    world: &perry_input::wit::WorldTypes,
) -> Result<crate::LoweredProgram<'r>> {
    let imports = source.functions(world);
    let mut types = TypeTable::new(ctx);
    let mut program = Program::new(ctx, &source.bodies, &mut types);
    program.index.bind(imports);
    let mut graph = Frames::default();
    let roots = program.seed(&mut graph, witnesses, &source.resources)?;
    if program
        .code
        .iter()
        .any(|b| b.effects.len() > super::relation::INPUT_BASE as usize)
    {
        return Err(Diagnostic::internal(
            "too many allocation sites in one function",
        ));
    }
    let rejected = dispatch::partition(&mut program.code, program.types)?;
    let layouts = super::layout::Layouts::new(program.ctx);
    let mut kernel = Kernel {
        frames: graph,
        rejected,
        ..Default::default()
    };
    let plans = kernel
        .close(&program.code, program.types, order(&program.code), layouts)?
        .ok_or_else(|| Diagnostic::internal("call requires a unique callable target"))?;
    drop(kernel);
    let Program { index, code, .. } = program;
    let dispatch = transfer::Emission {
        frames: &plans,
        code: &code,
        types: &types,
    };
    emit::module(ctx, dispatch, &index, roots)
}

impl<'h> Program<'h, '_> {
    #[cfg(test)]
    fn inspect(&self, graph: &mut Kernel) -> Result<Option<transfer::Bodies>> {
        let layouts = super::layout::Layouts::new(self.ctx);
        graph.close(&self.code, self.types, order(&self.code), layouts)
    }

    fn enter(&mut self, graph: &mut Frames, template: TemplateId) -> Result<InstanceId> {
        while let Some(body) =
            input::summary(&mut self.index, self.ctx, self.types, self.code.len())?
        {
            self.code.push(body);
        }
        if template == TemplateId::INIT {
            self.index.initialize(&mut self.code[0], self.types)?;
        }
        Ok(graph.allocate(template))
    }
}

struct CallGraph {
    calls: Vec<Vec<usize>>,
    groups: Vec<usize>,
}

fn order(code: &[body::Summary]) -> CallGraph {
    let calls: Vec<Vec<_>> = code
        .iter()
        .map(|b| {
            let mut successors = Vec::new();
            for c in &b.calls {
                match &c.callee {
                    body::Callee::Direct(t) => successors.push(t.index()),
                    body::Callee::Override {
                        inherited,
                        shadowed,
                        ..
                    } => {
                        successors.extend([inherited.index(), shadowed.index()]);
                    }
                    body::Callee::Member { builtins, property } => {
                        successors.extend(builtins.iter().map(|(_, t)| t.index()));
                        successors.push(property.index());
                    }
                    body::Callee::Callback(..) => {}
                }
            }
            successors
        })
        .collect();
    let mut graph = CallGraph {
        calls,
        groups: vec![0; code.len()],
    };
    graph.classify();
    graph
}

impl CallGraph {
    fn classify(&mut self) {
        for (i, c) in pliron_control::graph::components(&self.calls)
            .into_iter()
            .rev()
            .enumerate()
        {
            for k in c.nodes {
                self.groups[k] = i;
            }
        }
    }
}

impl kernel::Recursion for CallGraph {
    fn groups(&mut self, caller: TemplateId, callee: TemplateId, site: &body::Callee) -> &[usize] {
        let (a, b) = (caller.index(), callee.index());
        if matches!(site, body::Callee::Callback(..))
            && self.groups[a] != self.groups[b]
            && !self.calls[a].contains(&b)
        {
            self.calls[a].push(b);
            // Callees precede callers. Only a new edge against that order can close a cycle.
            if self.groups[a] < self.groups[b] {
                self.classify();
            }
        }
        &self.groups
    }
}
