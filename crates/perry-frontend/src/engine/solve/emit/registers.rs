use super::{
    FramePlan,
    value::{Block, put},
};
use crate::engine::{
    relation::{Place, Register},
    solve::body::{Branch, Effect},
};
use perry_mir::{
    self as mir, PlironResultExt, RecordType,
    capture::{Home, Installation, Scope},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::Context,
    op::Op,
    r#type::{Typed, TypedHandle},
    value::Value,
};

#[derive(Clone, Copy)]
enum Cell {
    Empty,
    Single,
    Direct(Value),
    Slot(Value),
    Global(Value),
    Pending(TypedHandle<RecordType>, Option<Value>),
    Binding(Value),
    Generation(Value),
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
        for &c in &plan.captures {
            if c.installation() == Installation::Snapshot {
                continue;
            }
            let t = plan.registers[c.slot as usize].site.storage;
            let name = super::symbol(format!("binding_{}_{}", plan.owner.0, c.slot))?;
            let ty = RecordType::get(ctx, name, Some(vec![("value".into(), t)])).to_diag(ctx)?;
            let ptr = matches!(c.scope, Scope::Iteration(_))
                .then(|| put(block, mir::LocalOp::new(ctx, ty.into()), ctx));
            cells[c.slot as usize] = Cell::Pending(ty, ptr);
        }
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
            Cell::Binding(_) | Cell::Generation(_) => {
                let ptr = self.location(block, ctx, r)?.unwrap();
                Ok(put(
                    block,
                    mir::FieldGetOp::new(ctx, ptr, "value".into()).to_diag(ctx)?,
                    ctx,
                ))
            }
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

    pub(super) fn location(
        &self,
        block: Block,
        ctx: &mut Context,
        r: Register,
    ) -> Result<Option<Value>> {
        Ok(match self.0[r as usize] {
            Cell::Binding(v) => Some(v),
            Cell::Generation(s) => Some(put(block, mir::LoadOp::new(ctx, s).to_diag(ctx)?, ctx)),
            _ => None,
        })
    }

    pub(super) fn bind(&mut self, r: Register, v: Value, by_value: bool) {
        if !matches!(self.0[r as usize], Cell::Global(_)) {
            self.0[r as usize] = if by_value {
                Cell::Direct(v)
            } else {
                Cell::Binding(v)
            };
        }
    }

    pub(super) fn assign(
        &mut self,
        block: Block,
        ctx: &mut Context,
        r: Register,
        v: Value,
    ) -> Result<()> {
        match self.0[r as usize] {
            Cell::Slot(s) | Cell::Global(s) => mir::StoreOp::new(ctx, s, v)
                .get_operation()
                .insert_at_back(block, ctx),
            Cell::Pending(ty, slot) => {
                let cell = put(block, mir::AllocOp::capture_cell(ctx, ty, vec![v]), ctx);
                self.0[r as usize] = if let Some(s) = slot {
                    mir::StoreOp::new(ctx, s, cell)
                        .get_operation()
                        .insert_at_back(block, ctx);
                    Cell::Generation(s)
                } else {
                    Cell::Binding(cell)
                };
            }
            Cell::Binding(_) | Cell::Generation(_) => {
                let ptr = self.location(block, ctx, r)?.unwrap();
                mir::FieldSetOp::new(ctx, ptr, "value".into(), v)
                    .get_operation()
                    .insert_at_back(block, ctx);
            }
            _ => self.store(r, v),
        };
        Ok(())
    }

    pub(super) fn carry(
        &self,
        block: Block,
        ctx: &mut Context,
        plan: &FramePlan,
        branch: Branch,
    ) -> Result<()> {
        for &c in &plan.captures {
            let Some(copy) = branch.carry(c, false) else {
                continue;
            };
            if copy.home == Home::Value {
                continue;
            }
            let Cell::Generation(s) = self.0[copy.slot as usize] else {
                return Err(Diagnostic::internal(
                    "loop binding has no current generation",
                ));
            };
            let ptr = self.location(block, ctx, copy.slot)?.unwrap();
            let ty = TypedHandle::<RecordType>::from_handle(ptr.get_type(ctx), ctx).to_diag(ctx)?;
            let value = put(
                block,
                mir::FieldGetOp::new(ctx, ptr, "value".into()).to_diag(ctx)?,
                ctx,
            );
            let fresh = put(block, mir::AllocOp::capture_cell(ctx, ty, vec![value]), ctx);
            mir::StoreOp::new(ctx, s, fresh)
                .get_operation()
                .insert_at_back(block, ctx);
        }
        Ok(())
    }
}
