use super::{
    scalar::Code,
    value::{Block, checked, pack, put},
};
use crate::engine::{
    relation::{Place, Register},
    solve::{body::Effect, issue::Instruction, member::Key, property::Property},
    types::TypeTable,
};
use perry_mir::{
    self as mir, Intrinsic as I,
    movement::{Decoder, Projection, Transport},
    site::{Operation, Wire},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, r#type::TypeHandle, value::Value};

struct Port<'a> {
    ctx: &'a mut Context,
    code: Code<'a>,
}

impl Projection for Port<'_> {
    type Value = Value;
    fn graph(&mut self, v: Value) -> Value {
        self.code.json(self.ctx, v)
    }
    fn decode(self, v: Value, ty: TypeHandle, decoder: Decoder) -> Value {
        match decoder {
            Decoder::Wire => put(
                self.code.block,
                mir::WitResultOp::new(self.ctx, v, ty),
                self.ctx,
            ),
            Decoder::Json => put(
                self.code.block,
                mir::JsonDecodeOp::new(self.ctx, v, ty),
                self.ctx,
            ),
        }
    }
}

pub(super) struct Boundary<'a> {
    plan: &'a super::FramePlan,
    types: &'a TypeTable,
    parents: Vec<Option<(Register, Property)>>,
}

impl<'a> Boundary<'a> {
    pub(super) fn new(plan: &'a super::FramePlan, types: &'a TypeTable) -> Self {
        Self {
            plan,
            types,
            parents: Vec::new(),
        }
    }

    pub(super) fn cross(
        &mut self,
        block: Block,
        ctx: &mut Context,
        v: Value,
        port: Wire,
    ) -> Result<Value> {
        let c = self
            .plan
            .crossing(port)
            .ok_or_else(|| Diagnostic::internal("missing WIT port"))?;
        checked(ctx, v, c.source)?;
        let types = self.types.registers();
        let code = Code { block, types };
        let graph = match c.transport(ctx, types) {
            Transport::Direct(p) => return pack(block, ctx, v, c.target, Some(p)),
            Transport::Import => {
                self.parents.resize(self.plan.registers.len(), None);
                let graph = code.json(ctx, v);
                code.service(ctx, I::JsonSnapshot, vec![graph])
            }
            Transport::Export => {
                let value = c.project(Port { ctx, code }, v);
                return checked(ctx, value, c.target);
            }
        };
        let value = if c.target == types.dynamic {
            graph
        } else {
            Port { ctx, code }.decode(graph, c.target, Decoder::Json)
        };
        checked(ctx, value, c.target)
    }

    /// WIT witnesses visit each parent before its children, before any guest aliases exist.
    pub(super) fn prepare(
        &mut self,
        code: Code<'_>,
        ctx: &mut Context,
        regs: &super::registers::Registers,
        op: Instruction<'_>,
    ) -> Result<()> {
        if self.parents.is_empty() {
            return Ok(());
        }
        match op {
            Effect::Access(m) => {
                if let Operation::FieldSet(parent, Key::Fixed(key), child) = m.command.operation {
                    self.parents[child.0.1 as usize] = Some((parent.0.1, key));
                }
            }
            Effect::Copy(child, to) => {
                if let Place::Local(parent) = to.place {
                    self.parents[child as usize] = self.parents[parent as usize];
                }
            }
            Effect::Allocate(mut child, _)
                if mir::present_type(ctx, self.plan.registers[child as usize].site.storage)
                    == code.types.dynamic =>
            {
                let mut path = Vec::new();
                while let Some(&Some((parent, key))) = self.parents.get(child as usize) {
                    let k = match key {
                        Property::Field(n) => code.text(ctx, self.types.name_str(n)),
                        Property::Item(i) => code.literal(ctx, f64::from(i)),
                        Property::Element => super::value::absent(
                            code.block,
                            ctx,
                            mir::Absent::Undefined,
                            mir::void_type(ctx),
                        ),
                        _ => unreachable!("WIT member"),
                    };
                    path.push(code.json(ctx, k));
                    child = parent;
                }
                if !path.is_empty() {
                    path.reverse();
                    let root = regs.read(code.block, ctx, child)?;
                    let root = code.json(ctx, root);
                    let keys = put(
                        code.block,
                        mir::ArrayNewOp::new(ctx, code.types.dynamic, path),
                        ctx,
                    );
                    code.effect(ctx, I::JsonOpenPath, vec![root, keys]);
                }
            }
            _ => {}
        }
        Ok(())
    }
}
