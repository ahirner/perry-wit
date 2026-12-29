use super::{
    FramePlan,
    registers::{Registers, State},
    value::{Block, checked, put},
};
use crate::engine::{
    relation::{OriginId, Register},
    solve::{
        HashMap,
        body::{Effect, Summary},
        member::{Edit, Key, Port},
    },
    types::{FuncIdentity, LocalIdx, TemplateId},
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
    fields: HashMap<LocalIdx, Field>,
}

#[derive(Default)]
pub(super) struct Closures(HashMap<OriginId, Environment>);

fn key(id: LocalIdx) -> String {
    format!("local_{}", { id.0 })
}

fn mismatch() -> Diagnostic {
    Diagnostic::internal("capture does not belong to the selected closure")
}

pub(super) struct Creation<'a> {
    pub(super) plan: &'a FramePlan,
    pub(super) summary: &'a Summary,
    pub(super) pc: u32,
    pub(super) slot: Register,
    pub(super) function: FuncIdentity,
}

impl Closures {
    pub(super) fn allocate(
        &mut self,
        block: Block,
        ctx: &mut Context,
        regs: &Registers,
        op: Creation<'_>,
    ) -> Result<Value> {
        let Creation {
            plan,
            summary,
            pc,
            slot,
            function,
        } = op;
        let (template, captured) = match function {
            FuncIdentity::Static(t) | FuncIdentity::Fresh(t) => (t, false),
            FuncIdentity::Capturing(t) => (t, true),
        };
        let ty = plan.registers[slot as usize].site.storage;
        let callable = mir::typed::<RecordType>(ctx, ty).ok_or_else(mismatch)?;
        let mut args = vec![put(
            block,
            mir::integer_constant(ctx, 32, template.0 as u64),
            ctx,
        )];
        if captured {
            let mut fields = HashMap::default();
            let mut values = Vec::new();
            let mut names = Vec::new();
            for e in &summary.effects[pc as usize + 1..] {
                let Effect::Access(m) = *e else { break };
                let Key::Capture(id) = m.key else { break };
                if m.base != slot || m.receiver != slot {
                    break;
                }
                let Edit::Data(Port::Write(r)) = m.edit else {
                    continue;
                };
                let (v, how) = match regs.location(block, ctx, r)? {
                    Some((p, guard)) => (p, Field::Reference(guard)),
                    None => (regs.read(block, ctx, r)?, Field::Snapshot),
                };
                fields.insert(id, how);
                names.push((key(id), v.get_type(ctx)));
                values.push(v);
            }
            let env = if values.len() == 1
                && let Some(field) = fields.values_mut().next()
                && let Field::Reference(guard) = *field
            {
                *field = Field::Location(guard);
                values[0]
            } else {
                let name = super::symbol(format!("captures_{}_{pc}", plan.owner.0))?;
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
            let sealed = mir::EnvironmentType::get(ctx);
            args.push(put(
                block,
                mir::EnvironmentViewOp::new(ctx, env, sealed.into()),
                ctx,
            ));
        }
        Ok(put(block, mir::AllocOp::new(ctx, callable, args), ctx))
    }

    pub(super) fn open(
        &self,
        block: Block,
        ctx: &mut Context,
        regs: &mut Registers,
        plan: &FramePlan,
        summary: &Summary,
        template: TemplateId,
    ) -> Result<()> {
        let Some(&receiver) = summary.parameters.first() else {
            return Ok(());
        };
        let mut object = None;
        for e in &summary.effects {
            let Effect::Access(m) = *e else { continue };
            let Key::Capture(id) = m.key else { continue };
            if m.base != receiver || m.receiver != receiver {
                continue;
            }
            let Edit::Data(Port::Read(r) | Port::Write(r)) = m.edit else {
                return Err(mismatch());
            };
            let (schema, env) = if let Some(pair) = object {
                pair
            } else {
                let origin = plan.receiver.ok_or_else(mismatch)?;
                let schema = self.0.get(&origin).ok_or_else(mismatch)?;
                if schema.template != template || receiver != 0 {
                    return Err(mismatch());
                }
                let base = regs.read(block, ctx, receiver)?;
                let opaque = put(
                    block,
                    mir::FieldGetOp::new(ctx, base, "env".into()).to_diag(ctx)?,
                    ctx,
                );
                let env = put(
                    block,
                    mir::EnvironmentViewOp::new(ctx, opaque, schema.record),
                    ctx,
                );
                object = Some((schema, env));
                (schema, env)
            };
            let field = schema.fields.get(&id).ok_or_else(mismatch)?;
            let value = match field {
                Field::Location(_) => env,
                _ => put(
                    block,
                    mir::FieldGetOp::new(ctx, env, key(id)).to_diag(ctx)?,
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
