use super::{
    Entry, FramePlan, Function, Idx,
    value::{self, Block, checked, finish, pack, put},
};
use crate::engine::{
    relation::{Place, Register},
    solve::{
        agenda::{Actual, Dispatch},
        body::Effect,
        issue::{Applied, Instructions},
        property::Provenance,
    },
};
use perry_mir::{self as mir, site::Wire};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    builtin::op_interfaces::SymbolOpInterface, context::Context, op::Op, r#type::Typed,
    value::Value,
};

struct Registers(Vec<Option<Value>>);

impl Registers {
    fn read(&self, r: Register) -> Result<Value> {
        self.0[r as usize]
            .ok_or_else(|| Diagnostic::internal(format!("read before definition in register {r}")))
    }
    fn store(&mut self, r: Register, v: Value) {
        self.0[r as usize] = Some(v);
    }
}

fn invoke(
    block: Block,
    ctx: &mut Context,
    regs: &mut Registers,
    call: Applied<'_>,
    functions: &[Function],
) -> Result<()> {
    let target = &functions[call.call.target.index()];
    if call.call.body.rest.is_some() {
        unimplemented!("collect remaining arguments")
    }
    let mut args = Vec::with_capacity(call.call.arity());
    for i in 0..call.call.arity() {
        let a = call.argument(ctx, i);
        let x = match a.actual {
            Actual::Value(r) => pack(block, ctx, regs.read(r)?, a.target, a.packing)?,
            Actual::Omitted => value::absent(block, ctx, mir::Absent::Undefined, a.target),
            Actual::Spread(..) => unimplemented!("consume argument sequence"),
        };
        args.push(x);
    }
    let reply = call.reply(ctx);
    let symbol = target.op.get_symbol_name(ctx);
    let op = mir::CallOp::new(ctx, symbol, args, vec![reply.movement.source]).get_operation();
    op.insert_at_back(block, ctx);
    let result = op.deref(ctx).get_result(0);
    let v = pack(block, ctx, result, reply.movement.target, reply.packing)?;
    let Place::Local(r) = reply.place else {
        return Err(Diagnostic::internal("nonlocal call result"));
    };
    regs.store(r, v);
    Ok(())
}

pub(super) fn body(
    ctx: &mut Context,
    dispatch: Dispatch<'_>,
    plans: &[FramePlan],
    plan: &FramePlan,
    functions: &[Function],
) -> Result<()> {
    let function = &functions[plan.owner.index()];
    let summary = &dispatch.code[dispatch.frames.items[plan.owner.index()].index()];
    let block = function.op.get_entry_block(ctx);
    let code = super::scalar::Code {
        block,
        types: dispatch.types.registers(),
    };
    let mut regs = Registers(vec![None; plan.registers.len()]);
    let adapter = matches!(function.entry, Entry::Adapter);
    let arguments = if adapter {
        &summary.calls[0].arguments
    } else {
        &summary.parameters
    };
    for (i, &r) in arguments.iter().enumerate() {
        let v = block.deref(ctx).get_argument(i);
        let param = if plan.boundary.is_some() {
            let c = plan
                .crossing(Wire::Parameter(i))
                .ok_or_else(|| Diagnostic::internal("missing parameter check"))?;
            value::boundary(block, ctx, v, c, dispatch.types.registers())?
        } else {
            v
        };
        regs.store(
            r,
            checked(ctx, param, plan.registers[r as usize].site.storage)?,
        );
    }
    let mut steps = Instructions::new(dispatch, plans, plan.owner);
    let mut executing = !adapter;
    while let Some((_, instruction)) = steps.next(ctx) {
        match instruction {
            Effect::Invoke(call) => {
                executing = true;
                invoke(block, ctx, &mut regs, call, functions)?;
            }
            _ if !executing => continue,
            Effect::Literal(r, val) => {
                let t = plan.registers[r as usize].site.storage;
                let v = value::literal(
                    block,
                    ctx,
                    dispatch.types.kind(val.ty),
                    val.origin == Provenance::Missing,
                    t,
                )?;
                regs.store(r, v);
            }
            Effect::Copy(r, dest) => {
                let v = checked(ctx, regs.read(r)?, dest.movement.source)?;
                let v = pack(block, ctx, v, dest.movement.target, dest.packing)?;
                match dest.place {
                    Place::Local(k) => regs.store(k, v),
                    Place::Result => {
                        let reply = if plan.boundary.is_some() {
                            let c = plan
                                .crossing(Wire::Result)
                                .ok_or_else(|| Diagnostic::internal("missing result check"))?;
                            value::boundary(block, ctx, v, c, dispatch.types.registers())?
                        } else if adapter {
                            let mov = plan.source_result(dispatch.types);
                            pack(
                                block,
                                ctx,
                                checked(ctx, v, mov.source)?,
                                mov.target,
                                mov.packing(ctx, dispatch.types.registers()),
                            )?
                        } else {
                            v
                        };
                        finish(block, ctx, function.result.map(|_| reply));
                        return Ok(());
                    }
                    _ => unimplemented!("nonlocal transfer"),
                }
            }
            Effect::Module(..) => unimplemented!("module environment"),
            Effect::Control(..) => unimplemented!("control transfer"),
            Effect::Advance(op, r, dst) => {
                let v = code.advance(ctx, op, regs.read(r)?);
                regs.store(
                    dst,
                    checked(ctx, v, plan.registers[dst as usize].site.storage)?,
                );
            }
            Effect::Compute(calc, r) => {
                let v = code.compute(ctx, calc, |_, k| regs.read(k))?;
                regs.store(r, v);
            }
            Effect::Allocate(..) | Effect::Access(..) => unimplemented!("heap operation"),
            Effect::Gather(..) => unimplemented!("variable arguments"),
        }
    }
    Err(Diagnostic::internal("function ended without a return"))
}
