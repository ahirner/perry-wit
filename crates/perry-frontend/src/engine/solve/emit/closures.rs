use super::{
    FramePlan,
    registers::{Registers, State},
    value::{Block, checked, put},
};
use crate::engine::{
    relation::OriginId,
    solve::{Idx, body::Summary, issue::Instructions, transfer::Emission},
    types::FuncIdentity,
};
use perry_mir::{self as mir, PlironResultExt, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::Context,
    r#type::{TypeHandle, TypedHandle},
    value::Value,
};

enum Environment {
    Location(TypedHandle<RecordType>, State),
    Record(TypedHandle<RecordType>, Vec<(TypeHandle, Option<State>)>),
}

fn key(index: usize) -> String {
    format!("local_{index}")
}
fn mismatch() -> Diagnostic {
    Diagnostic::internal("capture does not belong to the selected closure")
}

fn layout(
    ctx: &Context,
    producer: &Instructions<'_>,
    origin: OriginId,
    body: &Summary,
) -> Result<Environment> {
    let captures = &body.environment;
    let mut fields = Vec::with_capacity(captures.len());
    for binding in captures {
        let c = producer.captured(binding.outer).ok_or_else(mismatch)?;
        fields.push(match c.cell(ctx)? {
            Some((cell, state)) if captures.len() == 1 => {
                return Ok(Environment::Location(cell, state));
            }
            Some((cell, state)) => (cell.into(), Some(state)),
            None => (c.storage, None),
        });
    }
    let (owner, pc) = origin.0;
    let name = super::symbol(format!("captures_{owner}_{pc}"))?;
    let types = fields
        .iter()
        .enumerate()
        .map(|(i, f)| (key(i), f.0))
        .collect();
    Ok(Environment::Record(
        RecordType::get(ctx, name, Some(types)).to_diag(ctx)?,
        fields,
    ))
}

pub(super) fn allocate(
    operations: super::scalar::Code,
    ctx: &mut Context,
    regs: &Registers,
    producer: &Instructions<'_>,
    dispatch: &Emission<'_>,
    origin: OriginId,
    function: FuncIdentity,
) -> Result<Value> {
    let block = operations.block;
    let (template, env) = match function {
        FuncIdentity::Static(t) | FuncIdentity::Fresh(t) => (
            t,
            operations.service(ctx, mir::Intrinsic::JsonUndefined, vec![]),
        ),
        FuncIdentity::Capturing(t) => {
            let body = &dispatch.code[t.index()];
            let env = match layout(ctx, producer, origin, body)? {
                Environment::Location(cell, _) => {
                    let value = regs.location(block, ctx, body.environment[0].outer)?;
                    checked(ctx, value, cell.into())?
                }
                Environment::Record(record, fields) => {
                    let mut values = Vec::with_capacity(fields.len());
                    for ((ty, state), binding) in fields.into_iter().zip(&body.environment) {
                        let value = if state.is_some() {
                            regs.location(block, ctx, binding.outer)?
                        } else {
                            regs.read(block, ctx, binding.outer)?
                        };
                        values.push(checked(ctx, value, ty)?);
                    }
                    put(block, mir::AllocOp::new(ctx, record, values), ctx)
                }
            };
            (t, env)
        }
    };
    let id = put(
        block,
        mir::integer_constant(ctx, 32, template.0 as u64),
        ctx,
    );
    Ok(operations.service(ctx, mir::Intrinsic::JsonClosure, vec![id, env]))
}

pub(super) fn open(
    block: Block,
    ctx: &mut Context,
    regs: &mut Registers,
    plan: &FramePlan,
    summary: &Summary,
    steps: &Instructions<'_>,
) -> Result<()> {
    if summary.environment.is_empty() {
        return Ok(());
    }
    if summary.parameters.first() != Some(&0) {
        return Err(mismatch());
    }
    let (origin, _, producer) = steps.environment().ok_or_else(mismatch)?;
    let base = regs.read(block, ctx, 0)?;
    match layout(ctx, &producer, origin, summary)? {
        Environment::Location(cell, state) => {
            let env = put(
                block,
                mir::CallableEnvironmentOp::new(ctx, base, cell.into()),
                ctx,
            );
            regs.bind(summary.environment[0].inner, env, Some(state));
        }
        Environment::Record(record, fields) => {
            let env = put(
                block,
                mir::CallableEnvironmentOp::new(ctx, base, record.into()),
                ctx,
            );
            for (i, ((_, state), binding)) in
                fields.into_iter().zip(&summary.environment).enumerate()
            {
                let value = put(
                    block,
                    mir::FieldGetOp::new(ctx, env, key(i)).to_diag(ctx)?,
                    ctx,
                );
                let r = binding.inner;
                if state.is_none() {
                    checked(ctx, value, plan.registers[r as usize].site.storage)?;
                }
                regs.bind(r, value, state);
            }
        }
    }
    Ok(())
}
