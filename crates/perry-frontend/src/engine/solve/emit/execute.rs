use super::{
    Entry, FramePlan, Idx, Symbols,
    value::{self, Block, checked, pack, put},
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
use perry_mir::{self as mir, PlironResultExt, site::Wire};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{builtin::op_interfaces::SymbolOpInterface, context::Context, op::Op, value::Value};

#[derive(Clone, Copy)]
enum Cell {
    Empty,
    Single,
    Direct(Value),
    Slot(Value),
}

struct Registers(Vec<Cell>);

impl Registers {
    fn new(
        ctx: &mut Context,
        block: Block,
        plan: &FramePlan,
        summary: &crate::engine::solve::body::Summary,
    ) -> Self {
        let mut cells = vec![Cell::Empty; plan.registers.len()];
        if summary.block != 0 {
            for e in &summary.effects {
                if let Effect::Copy(_, Place::Local(r)) = *e {
                    let i = r as usize;
                    cells[i] = match cells[i] {
                        Cell::Empty => Cell::Single,
                        Cell::Single => Cell::Slot(put(
                            block,
                            mir::LocalOp::new(ctx, plan.registers[i].site.storage),
                            ctx,
                        )),
                        other => other,
                    };
                }
            }
        }
        Self(cells)
    }
    fn read(&self, block: Block, ctx: &mut Context, r: Register) -> Result<Value> {
        match self.0[r as usize] {
            Cell::Direct(v) => Ok(v),
            Cell::Slot(s) => Ok(put(block, mir::LoadOp::new(ctx, s).to_diag(ctx)?, ctx)),
            _ => Err(Diagnostic::internal(format!(
                "read before definition in register {r}"
            ))),
        }
    }
    fn store(&mut self, r: Register, v: Value) {
        self.0[r as usize] = Cell::Direct(v);
    }

    fn assign(&mut self, block: Block, ctx: &mut Context, r: Register, v: Value) {
        if let Cell::Slot(s) = self.0[r as usize] {
            mir::StoreOp::new(ctx, s, v)
                .get_operation()
                .insert_at_back(block, ctx);
        } else {
            self.store(r, v);
        }
    }
}

fn invoke(
    block: Block,
    ctx: &mut Context,
    regs: &mut Registers,
    call: Applied<'_>,
    functions: &Symbols,
) -> Result<()> {
    let target = &functions[call.call.target];
    if call.call.body.rest.is_some() {
        unimplemented!("collect remaining arguments")
    }
    let mut args = Vec::with_capacity(call.call.arity());
    for i in 0..call.call.arity() {
        let a = call.argument(ctx, i);
        let x = match a.actual {
            Actual::Value(r) => {
                let v = regs.read(block, ctx, r)?;
                pack(block, ctx, v, a.target, a.packing)?
            }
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
    functions: &Symbols,
) -> Result<()> {
    let function = &functions[plan.owner];
    let summary = &dispatch.code[dispatch.frames.items[plan.owner.index()].index()];
    let block = function.op.get_entry_block(ctx);
    let mut flow = super::flow::Flow::new(ctx, &function.op);
    let mut regs = Registers::new(ctx, block, plan, summary);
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
        if let Effect::Control(branch) = instruction {
            flow.transfer(ctx, branch, dispatch.types.registers(), |b, c, r| {
                regs.read(b, c, r)
            })?;
            continue;
        }
        let Some(code) = flow.code(dispatch.types.registers()) else {
            continue;
        };
        let block = code.block;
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
                let v = regs.read(block, ctx, r)?;
                let v = checked(ctx, v, dest.movement.source)?;
                let v = pack(block, ctx, v, dest.movement.target, dest.packing)?;
                match dest.place {
                    Place::Local(k) => regs.assign(block, ctx, k, v),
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
                        flow.reply(ctx, function.result.map(|_| reply))?;
                    }
                    _ => unimplemented!("nonlocal transfer"),
                }
            }
            Effect::Module(..) => unimplemented!("module environment"),
            Effect::Control(..) => unreachable!(),
            Effect::Advance(op, r, dst) => {
                let v = regs.read(block, ctx, r)?;
                let v = code.advance(ctx, op, v);
                regs.store(
                    dst,
                    checked(ctx, v, plan.registers[dst as usize].site.storage)?,
                );
            }
            Effect::Compute(calc, r) => {
                let v = code.compute(ctx, calc, |ctx, k| regs.read(block, ctx, k))?;
                regs.store(r, v);
            }
            Effect::Allocate(..) | Effect::Access(..) => unimplemented!("heap operation"),
            Effect::Gather(..) => unimplemented!("variable arguments"),
        }
    }
    flow.close()
}
