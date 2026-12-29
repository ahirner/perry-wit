use super::{
    FramePlan,
    registers::{Registers, State},
    value::{Block, checked, put},
};
use crate::engine::{
    relation::OriginId,
    solve::{HashMap, Idx, body::Summary},
    types::{FuncIdentity, TemplateId},
};
use perry_mir::{self as mir, PlironResultExt, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::Context,
    r#type::{TypeHandle, Typed},
    value::Value,
};

enum Field {
    Location(State),
    Reference(State),
    Snapshot,
}

struct Environment {
    template: TemplateId,
    record: TypeHandle,
    fields: Vec<Field>,
}

#[derive(Default)]
pub(super) struct Closures(HashMap<OriginId, Environment>);

fn key(index: usize) -> String {
    format!("local_{index}")
}

fn mismatch() -> Diagnostic {
    Diagnostic::internal("capture does not belong to the selected closure")
}

pub(super) struct Creation<'a> {
    pub(super) plan: &'a FramePlan,
    pub(super) code: &'a [Summary],
    pub(super) pc: u32,
    pub(super) function: FuncIdentity,
}

impl Closures {
    pub(super) fn allocate(
        &mut self,
        operations: super::scalar::Code,
        ctx: &mut Context,
        regs: &Registers,
        op: Creation<'_>,
    ) -> Result<Value> {
        let Creation {
            plan,
            code,
            pc,
            function,
        } = op;
        let (template, captured) = match function {
            FuncIdentity::Static(t) | FuncIdentity::Fresh(t) => (t, false),
            FuncIdentity::Capturing(t) => (t, true),
        };
        let block = operations.block;
        let id = put(
            block,
            mir::integer_constant(ctx, 32, template.0 as u64),
            ctx,
        );
        let env = if captured {
            let layout = &code[template.index()].environment;
            let mut fields = Vec::with_capacity(layout.len());
            let mut values = Vec::with_capacity(layout.len());
            for capture in layout {
                let r = capture.outer;
                let (v, how) = match regs.location(block, ctx, r)? {
                    Some((p, guard)) => (p, Field::Reference(guard)),
                    None => (regs.read(block, ctx, r)?, Field::Snapshot),
                };
                fields.push(how);
                values.push(v);
            }
            let env = if values.len() == 1
                && let Some(field) = fields.first_mut()
                && let Field::Reference(guard) = *field
            {
                *field = Field::Location(guard);
                values[0]
            } else {
                let name = super::symbol(format!("captures_{}_{pc}", plan.owner.0))?;
                let names = values
                    .iter()
                    .enumerate()
                    .map(|(i, v)| (key(i), v.get_type(ctx)))
                    .collect();
                let record = RecordType::get(ctx, name, Some(names)).to_diag(ctx)?;
                put(block, mir::AllocOp::new(ctx, record, values), ctx)
            };
            let origin = OriginId((plan.owner.0, pc));
            self.0.insert(
                origin,
                Environment {
                    record: env.get_type(ctx),
                    template,
                    fields,
                },
            );
            env
        } else {
            operations.service(ctx, mir::Intrinsic::JsonUndefined, vec![])
        };
        Ok(operations.service(ctx, mir::Intrinsic::JsonClosure, vec![id, env]))
    }

    pub(super) fn open(
        &self,
        block: Block,
        ctx: &mut Context,
        regs: &mut Registers,
        plan: &FramePlan,
        summary: &Summary,
        receiver: Option<(OriginId, TemplateId)>,
    ) -> Result<()> {
        if summary.environment.is_empty() {
            return Ok(());
        }
        let (origin, template) = receiver.ok_or_else(mismatch)?;
        let schema = self.0.get(&origin).ok_or_else(mismatch)?;
        if schema.template != template
            || summary.parameters.first() != Some(&0)
            || schema.fields.len() != summary.environment.len()
        {
            return Err(mismatch());
        }
        let base = regs.read(block, ctx, 0)?;
        let env = put(
            block,
            mir::CallableEnvironmentOp::new(ctx, base, schema.record),
            ctx,
        );
        for (i, (field, capture)) in schema.fields.iter().zip(&summary.environment).enumerate() {
            let r = capture.inner;
            let value = match field {
                Field::Location(_) => env,
                _ => put(
                    block,
                    mir::FieldGetOp::new(ctx, env, key(i)).to_diag(ctx)?,
                    ctx,
                ),
            };
            let guarded = match field {
                Field::Snapshot => {
                    checked(ctx, value, plan.registers[r as usize].site.storage)?;
                    None
                }
                Field::Location(checked) | Field::Reference(checked) => Some(*checked),
            };
            regs.bind(r, value, guarded);
        }
        Ok(())
    }
}
