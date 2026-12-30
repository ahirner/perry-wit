//! The module owns all function symbols before any call is issued.
mod access;
mod boundary;
mod closures;
mod dynamic;
mod execute;
mod flow;
mod record;
mod registers;
mod routine;
mod scalar;
mod value;

use super::{
    FramePlan, Idx, InstanceId,
    input::ModuleIndex,
    issue::{Entry, Start},
    transfer::Emission,
};
use crate::{ExportTarget, LoweredProgram, MAIN};
use perry_input::{ExportDeclaration, Target, Witness, Witnesses};
use perry_mir::PlironResultExt;
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    builtin::{
        op_interfaces::SingleBlockRegionInterface,
        ops::{FuncOp, ModuleOp},
        types::FunctionType,
    },
    context::Context,
    identifier::Identifier,
    op::Op,
    r#type::TypeHandle,
};

fn symbol(name: String) -> Result<Identifier> {
    Identifier::try_from(name)
        .map_err(|e| Diagnostic::internal(format!("invalid MIR symbol {e:?}")))
}

struct Function {
    op: FuncOp,
    adapter: bool,
    result: Option<TypeHandle>,
}

struct Symbols<'a> {
    positions: &'a [usize],
    entries: Vec<Function>,
    first: usize,
}

impl std::ops::Index<InstanceId> for Symbols<'_> {
    type Output = Function;
    fn index(&self, id: InstanceId) -> &Self::Output {
        &self.entries[self.positions[id.index()] - self.first]
    }
}

pub(super) fn module<'r>(
    ctx: &mut Context,
    d: Emission<'_>,
    index: &ModuleIndex<'_>,
    roots: Witnesses<'r, Target<InstanceId>>,
) -> Result<LoweredProgram<'r>> {
    let module = ModuleOp::new(ctx, symbol("perry".into())?);
    let mut entries = roots
        .iter()
        .enumerate()
        .filter_map(|(i, w)| match w {
            Witness::Export(decl, Target::Function(id)) => Some((id, i, decl)),
            _ => None,
        })
        .peekable();
    let exported = entries.peek().is_some();
    let declare = |ctx: &mut Context,
                   name: String,
                   entry: Entry<'_>,
                   params: Vec<TypeHandle>|
     -> Result<Function> {
        let (start, result) = entry.signature(d.code, exported, perry_mir::void_type(ctx));
        let ty = FunctionType::get(ctx, params, result.into_iter().collect());
        let op = FuncOp::new(ctx, symbol(name)?, ty);
        if !matches!(start, Start::Sync) {
            perry_mir::set_async(ctx, &op);
        }
        let adapter = matches!(entry, Entry::Adapter(..));
        if adapter {
            perry_mir::set_exported(ctx, &op);
        }
        module.append_operation(ctx, op.get_operation(), 0);
        if matches!(start, Start::AfterInitialization) {
            let block = op.get_entry_block(ctx);
            let code = scalar::Code {
                block,
                types: d.types.registers(),
            };
            let promise = code.service(ctx, perry_mir::Intrinsic::ModuleInitialize, vec![]);
            value::put(
                block,
                perry_mir::AwaitOp::new(ctx, promise).to_diag(ctx)?,
                ctx,
            );
        }
        Ok(Function {
            op,
            adapter,
            result,
        })
    };
    let first = usize::from(
        exported
            && index.view(super::TemplateId::INIT).body.is_empty()
            && d.code[0].links.is_empty(),
    );
    let emitted = &d.frames.plans[first..];
    let mut functions = Vec::with_capacity(emitted.len());
    for plan in emitted {
        let i = plan.owner.index();
        let k = plan.template.index();
        let body = &d.code[k];
        let f = if i == 0 {
            if exported {
                declare(
                    ctx,
                    perry_mir::INITIALIZER.into(),
                    Entry::Initializer,
                    vec![],
                )?
            } else {
                declare(ctx, MAIN.into(), Entry::Command, vec![])?
            }
        } else if let Some((_, order, decl)) = entries.next_if(|(id, _, _)| **id == plan.owner) {
            let call = &body.calls[0];
            let (name, params, result) = match decl {
                ExportDeclaration::Function(f, _) => {
                    let (wire, _) = plan
                        .boundary
                        .as_ref()
                        .ok_or_else(|| Diagnostic::internal("missing WIT signature"))?;
                    (
                        perry_input::adapter_name(order),
                        wire.params.to_vec(),
                        f.function.result.map(|_| wire.result),
                    )
                }
                ExportDeclaration::Source(name) => (
                    name.clone(),
                    call.arguments
                        .iter()
                        .map(|&r| plan.registers[r as usize].site.storage)
                        .collect(),
                    Some(plan.source_result(d.types).target),
                ),
                ExportDeclaration::Destructor(_) => unimplemented!("resource destructor"),
            };
            declare(ctx, name, Entry::Adapter(body, result), params)?
        } else {
            let params = plan.registers[..body.arity as usize + usize::from(body.rest.is_some())]
                .iter()
                .map(|p| p.site.storage)
                .collect();
            let name = format!("guest_{i}");
            declare(ctx, name, Entry::Guest(body, plan.result.storage), params)?
        };
        functions.push(f);
    }
    let functions = Symbols {
        positions: &d.frames.positions,
        first,
        entries: functions,
    };
    for plan in emitted {
        let f = &functions[plan.owner];
        if !f.adapter && plan.boundary.is_some() {
            let declaration = index.view(plan.template);
            boundary::Boundary::new(plan, d.types).invoke(
                ctx,
                &f.op,
                declaration.name,
                declaration.asynchronous,
                super::issue::Instructions::new(d, plan.owner).inputs(),
            )?;
        } else {
            execute::body(ctx, d, plan, &functions)?;
        }
    }
    let mut exports = Vec::with_capacity(roots.len());
    for root in roots {
        exports.push(match root {
            Witness::Command(w) => {
                let op = if exported {
                    let f = declare(ctx, MAIN.into(), Entry::Command, vec![])?;
                    value::empty_command(ctx, &f.op);
                    f.op
                } else {
                    functions[InstanceId(0)].op.clone()
                };
                ExportTarget::Command(op, w)
            }
            Witness::Export(decl, Target::Function(id)) => {
                let op = functions[id].op.clone();
                let (wit, annotations, source) = match decl {
                    ExportDeclaration::Function(w, spans) => (Some(w), spans, None),
                    ExportDeclaration::Source(s) => (None, Vec::new(), Some(s)),
                    ExportDeclaration::Destructor(_) => unimplemented!("resource destructor"),
                };
                ExportTarget::Function(op, wit, annotations, source)
            }
            _ => unimplemented!("resource method"),
        });
    }
    Ok(LoweredProgram { module, exports })
}
