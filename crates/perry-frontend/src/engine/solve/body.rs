use super::{HashMap, LocalId, TemplateId, Ty, Value, member::Member};
use crate::engine::relation::{Action, Register};

pub(super) struct Call {
    pub(super) callee: TemplateId,
    pub(super) arguments: Vec<Register>,
    pub(super) spread: Option<Register>,
    pub(super) receiver: Option<Register>,
    pub(super) result: Register,
}

#[derive(Default)]
pub(super) struct Summary {
    pub(super) size: usize,
    pub(super) parameters: Vec<Register>,
    pub(super) rest: Option<Register>,
    pub(super) allocations: Vec<(Register, Ty)>,
    pub(super) locals: HashMap<LocalId, Register>,
    pub(super) sites: Vec<Register>,
    pub(super) constants: Vec<(Register, Value)>,
    pub(super) actions: Vec<Action>,
    pub(super) members: Vec<Member>,
    pub(super) calls: Vec<Call>,
}
