use super::{HashMap, LocalId, TemplateId, Ty, Value, member::Member};
use crate::engine::relation::{Place, Register};

pub(super) struct Call {
    pub(super) callee: TemplateId,
    pub(super) arguments: Vec<Register>,
    pub(super) spread: Option<Register>,
    pub(super) receiver: Option<Register>,
    pub(super) result: Register,
}

#[derive(Clone, Copy)]
pub(super) enum Effect {
    Copy(Register, Place),
    Compute(super::arithmetic::Expression, Register),
    Access(Member),
    Literal(Register, Value),
    Allocate(Register, Ty),
}

#[derive(Default)]
pub(super) struct Summary {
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
