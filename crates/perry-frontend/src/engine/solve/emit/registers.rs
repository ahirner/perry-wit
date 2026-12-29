use super::{
    FramePlan,
    value::{Block, put},
};
use crate::engine::{
    relation::{Place, Register},
    solve::body::Effect,
};
use perry_mir::{self as mir, PlironResultExt};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, op::Op, value::Value};

#[derive(Clone, Copy)]
enum Cell {
    Empty,
    Single,
    Direct(Value),
    Slot(Value),
    Global(Value),
}

pub(super) struct Registers(Vec<Cell>);

impl Registers {
    pub(super) fn new(
        ctx: &mut Context,
        block: Block,
        plan: &FramePlan,
        summary: &crate::engine::solve::body::Summary,
    ) -> Result<Self> {
        let mut cells = vec![Cell::Empty; plan.registers.len()];
        for e in &summary.effects {
            match *e {
                Effect::Module(id, port) => {
                    use crate::engine::solve::member::Port;
                    let (Port::Read(r) | Port::Write(r)) = port;
                    let cell = &mut cells[r as usize];
                    if !matches!(cell, Cell::Global(_)) {
                        let name = super::symbol(format!("binding_{id}"))?;
                        let ty = plan.registers[r as usize].site.storage;
                        *cell = Cell::Global(put(block, mir::GlobalOp::new(ctx, name, ty), ctx));
                    }
                }
                Effect::Copy(_, Place::Local(r)) if summary.block != 0 => {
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
                _ => {}
            }
        }
        Ok(Self(cells))
    }
    pub(super) fn read(&self, block: Block, ctx: &mut Context, r: Register) -> Result<Value> {
        match self.0[r as usize] {
            Cell::Direct(v) => Ok(v),
            Cell::Global(s) => Ok(put(
                block,
                mir::GlobalLoadOp::new(ctx, s).to_diag(ctx)?,
                ctx,
            )),
            Cell::Slot(s) => Ok(put(block, mir::LoadOp::new(ctx, s).to_diag(ctx)?, ctx)),
            _ => Err(Diagnostic::internal(format!(
                "read before definition in register {r}"
            ))),
        }
    }
    pub(super) fn store(&mut self, r: Register, v: Value) {
        self.0[r as usize] = Cell::Direct(v);
    }

    pub(super) fn assign(&mut self, block: Block, ctx: &mut Context, r: Register, v: Value) {
        if let Cell::Slot(s) | Cell::Global(s) = self.0[r as usize] {
            mir::StoreOp::new(ctx, s, v)
                .get_operation()
                .insert_at_back(block, ctx);
        } else {
            self.store(r, v);
        }
    }
}
