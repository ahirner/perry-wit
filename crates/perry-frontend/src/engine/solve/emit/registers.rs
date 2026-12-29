use super::{
    FramePlan,
    value::{Block, put},
};
use crate::engine::{
    relation::{Place, Register},
    solve::{
        body::{Address, Branch, Effect},
        issue::Captured,
    },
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
    Binding(Pointer, State),
}

#[derive(Clone, Copy)]
enum Pointer {
    Fixed(Value),
    Generation(Value),
}

impl Pointer {
    fn load(self, b: Block, ctx: &mut Context) -> Result<Value> {
        match self {
            Self::Fixed(p) => Ok(p),
            Self::Generation(s) => Ok(put(b, mir::LoadOp::new(ctx, s).to_diag(ctx)?, ctx)),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum State {
    Ready,
    Checked(Option<usize>),
}

impl State {
    fn check(self, b: Block, ctx: &mut Context, p: Value) -> Result<()> {
        if let State::Checked(_) = self {
            let ready = put(
                b,
                mir::FieldGetOp::new(ctx, p, "initialized".into()).to_diag(ctx)?,
                ctx,
            );
            mir::RequireInitializedOp::new(ctx, ready)
                .get_operation()
                .insert_at_back(b, ctx);
        }
        Ok(())
    }
}

pub(super) struct Registers {
    cells: Vec<Cell>,
    reservations: Vec<(usize, Register, Option<usize>)>,
}

impl Captured {
    pub(super) fn cell(&self, ctx: &Context) -> Result<Option<(TypedHandle<RecordType>, State)>> {
        let mut fields = Vec::new();
        let state = match self.installation {
            Installation::Snapshot => return Ok(None),
            Installation::AtEntry(_) => {
                fields.push((
                    "initialized".into(),
                    mir::SignatureType::Predicate.canonical(ctx),
                ));
                State::Checked(None)
            }
            Installation::AtDeclaration => State::Ready,
        };
        fields.push(("value".into(), self.storage));
        let name = super::symbol(format!("binding_{}_{}", self.owner.0, self.slot))?;
        Ok(Some((
            RecordType::get(ctx, name, Some(fields)).to_diag(ctx)?,
            state,
        )))
    }
}

impl Registers {
    pub(super) fn new(
        ctx: &mut Context,
        block: Block,
        plan: &FramePlan,
        summary: &crate::engine::solve::body::Summary,
    ) -> Result<Self> {
        let mut cells = vec![Cell::Empty; plan.registers.len()];
        let mut reservations = Vec::new();
        for &c in &plan.captures {
            let binding = Captured {
                owner: plan.owner,
                slot: c.slot,
                storage: plan.registers[c.slot as usize].site.storage,
                installation: c.installation(),
            };
            let Some((ty, _)) = binding.cell(ctx)? else {
                continue;
            };
            if let Installation::AtEntry(w) = binding.installation {
                reservations.push((w.enter, c.slot, w.initialize));
            }
            let ptr = matches!(c.scope, Scope::Iteration(_))
                .then(|| put(block, mir::LocalOp::new(ctx, ty.into()), ctx));
            cells[c.slot as usize] = Cell::Pending(ty, ptr);
        }
        for link in &summary.links {
            if let Address::Module(id) = link.address {
                let i = link.local as usize;
                let name = super::symbol(format!("binding_{id}"))?;
                let ty = plan.registers[i].site.storage;
                cells[i] = Cell::Global(put(block, mir::GlobalOp::new(ctx, name, ty), ctx));
            }
        }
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
        reservations.sort_unstable_by_key(|r| std::cmp::Reverse(r.0));
        Ok(Self {
            cells,
            reservations,
        })
    }
    pub(super) fn read(&self, block: Block, ctx: &mut Context, r: Register) -> Result<Value> {
        match self.cells[r as usize] {
            Cell::Direct(v) => Ok(v),
            Cell::Binding(loc, state) => {
                let ptr = loc.load(block, ctx)?;
                state.check(block, ctx, ptr)?;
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
    pub(super) fn check(&self, b: Block, ctx: &mut Context, r: Register) -> Result<()> {
        match self.cells[r as usize] {
            Cell::Global(s) => {
                let flag = put(b, mir::GlobalInitializedOp::new(ctx, s), ctx);
                mir::RequireInitializedOp::new(ctx, flag)
                    .get_operation()
                    .insert_at_back(b, ctx);
            }
            Cell::Binding(loc, state) => {
                let ptr = loc.load(b, ctx)?;
                state.check(b, ctx, ptr)?;
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn store(&mut self, r: Register, v: Value) {
        self.cells[r as usize] = Cell::Direct(v);
    }

    pub(super) fn location(&self, block: Block, ctx: &mut Context, r: Register) -> Result<Value> {
        match self.cells[r as usize] {
            Cell::Binding(loc, _) => loc.load(block, ctx),
            _ => Err(Diagnostic::internal("capture requires a binding location")),
        }
    }

    pub(super) fn bind(&mut self, r: Register, v: Value, state: Option<State>) {
        if !matches!(self.cells[r as usize], Cell::Global(_)) {
            self.cells[r as usize] = match state {
                None => Cell::Direct(v),
                Some(s) => Cell::Binding(Pointer::Fixed(v), s),
            };
        }
    }

    pub(super) fn enter(
        &mut self,
        block: Option<Block>,
        ctx: &mut Context,
        plan: &FramePlan,
        pc: usize,
    ) -> Result<()> {
        while let Some((_, r, at)) = self.reservations.pop_if(|t| t.0 == pc) {
            let Some(b) = block else { continue };
            let ty = plan.registers[r as usize].site.storage;
            let flag = put(b, mir::integer_constant(ctx, 1, 0), ctx);
            let empty = put(b, mir::UndefOp::new(ctx, ty), ctx);
            self.allocate(b, ctx, r, vec![flag, empty], State::Checked(at))?;
        }
        Ok(())
    }

    fn allocate(
        &mut self,
        b: Block,
        ctx: &mut Context,
        r: Register,
        values: Vec<Value>,
        state: State,
    ) -> Result<()> {
        let Cell::Pending(ty, addr) = self.cells[r as usize] else {
            return Err(Diagnostic::internal("binding is already allocated"));
        };
        let cell = put(b, mir::AllocOp::capture_cell(ctx, ty, values), ctx);
        let location = if let Some(s) = addr {
            mir::StoreOp::new(ctx, s, cell)
                .get_operation()
                .insert_at_back(b, ctx);
            Pointer::Generation(s)
        } else {
            Pointer::Fixed(cell)
        };
        self.cells[r as usize] = Cell::Binding(location, state);
        Ok(())
    }

    pub(super) fn assign(
        &mut self,
        b: Block,
        ctx: &mut Context,
        r: Register,
        v: Value,
        pc: usize,
    ) -> Result<()> {
        match self.cells[r as usize] {
            Cell::Slot(s) | Cell::Global(s) => mir::StoreOp::new(ctx, s, v)
                .get_operation()
                .insert_at_back(b, ctx),
            Cell::Pending(..) => self.allocate(b, ctx, r, vec![v], State::Ready)?,
            Cell::Binding(loc, state) => {
                let ptr = loc.load(b, ctx)?;
                if matches!(state, State::Checked(Some(k)) if k==pc) {
                    let flag = put(b, mir::integer_constant(ctx, 1, 1), ctx);
                    mir::FieldSetOp::new(ctx, ptr, "initialized".into(), flag)
                        .get_operation()
                        .insert_at_back(b, ctx);
                } else {
                    state.check(b, ctx, ptr)?;
                }
                mir::FieldSetOp::new(ctx, ptr, "value".into(), v)
                    .get_operation()
                    .insert_at_back(b, ctx);
            }
            _ => self.store(r, v),
        };
        Ok(())
    }

    pub(super) fn carry(
        &self,
        b: Block,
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
            let Cell::Binding(loc @ Pointer::Generation(s), state) = self.cells[copy.slot as usize]
            else {
                return Err(Diagnostic::internal(
                    "loop binding has no current generation",
                ));
            };
            let ptr = loc.load(b, ctx)?;
            let ty = TypedHandle::<RecordType>::from_handle(ptr.get_type(ctx), ctx).to_diag(ctx)?;
            let mut fields = Vec::new();
            if matches!(state, State::Checked(_)) {
                fields.push(put(
                    b,
                    mir::FieldGetOp::new(ctx, ptr, "initialized".into()).to_diag(ctx)?,
                    ctx,
                ));
            }
            fields.push(put(
                b,
                mir::FieldGetOp::new(ctx, ptr, "value".into()).to_diag(ctx)?,
                ctx,
            ));
            let fresh = put(b, mir::AllocOp::capture_cell(ctx, ty, fields), ctx);
            mir::StoreOp::new(ctx, s, fresh)
                .get_operation()
                .insert_at_back(b, ctx);
        }
        Ok(())
    }
}
