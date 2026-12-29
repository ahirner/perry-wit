use super::{HashMap, LocalId, TemplateId, Ty, Value, member::Member};
use crate::engine::relation::{Place, Register};

pub(super) struct Call {
    pub(super) after: usize,
    pub(super) callee: TemplateId,
    pub(super) arguments: Vec<Register>,
    pub(super) spread: Option<Register>,
    pub(super) receiver: Option<Register>,
    pub(super) result: Register,
}

#[derive(Clone, Copy)]
pub(super) enum Effect {
    Copy(Register, Place),
    Module(LocalId, super::member::Port<Register>),
    Compute(super::arithmetic::Expression, Register),
    Advance(perry_hir::ir::UpdateOp, Register, Register),
    Access(Member),
    Literal(Register, Value),
    Allocate(Register, Ty),
}

#[derive(Clone, Copy)]
pub(super) enum Branch {
    If(Register),
    Nullish(Register),
    Else,
    Loop(Option<Register>),
    Test(Register),
    Advance(Option<Register>),
    End,
    Label(crate::engine::types::NameId),
    Break(Option<crate::engine::types::NameId>),
    Continue(Option<crate::engine::types::NameId>),
}

pub(super) struct Boundary {
    pub(super) effects: usize,
    pub(super) calls: usize,
    pub(super) branch: Branch,
}

#[derive(Default)]
pub(super) struct Summary {
    pub(super) blocks: Vec<Boundary>,
    pub(super) bindings: Vec<super::bindings::Binding>,
    pub(super) contract: Option<super::root::Contract>,
    pub(super) requests: Vec<Ty>,
    pub(super) parameters: Vec<Register>,
    pub(super) rest: Option<Register>,
    #[cfg(test)]
    pub(super) locals: HashMap<LocalId, Register>,
    pub(super) effects: Vec<Effect>,
    pub(super) calls: Vec<Call>,
}
