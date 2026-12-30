use super::{LocalId, TemplateId, Ty, Value, member::Member};
use crate::engine::relation::{Place, Register};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Receiver {
    Array,
    Text,
    Native(Ty),
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
#[derive(Debug)]
pub(super) enum Callee {
    Direct(TemplateId),
    Callback(Option<Register>, Option<(TemplateId, u32)>),
    Member {
        builtins: std::rc::Rc<Vec<(Receiver, TemplateId)>>,
        property: TemplateId,
    },
    Override {
        expected: Option<(u32, crate::engine::types::NameId)>,
        inherited: TemplateId,
        shadowed: TemplateId,
    },
}

pub(super) struct Call {
    pub(super) callee: Callee,
    pub(super) arguments: Vec<Register>,
    pub(super) spread: Option<Register>,
    pub(super) result: Register,
    pub(super) handler: Option<Register>,
}

#[derive(Clone, Copy)]
pub(super) enum Effect<
    M = Member,
    C = usize,
    D = Place,
    E = super::arithmetic::Expression,
    A = Ty,
    F = Register,
> {
    Control(Branch),
    CheckBinding(Register),
    Resume(Register, Suspension, Register),
    Invoke(C),
    Callable(F, Register, Option<(u32, bool)>),
    Copy(Register, D),
    Counter(Register, Limit, Register),
    Compute(E, Register),
    Access(M),
    Literal(Register, Value),
    Allocate(Register, A),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Suspension {
    Await(Option<Register>),
    Forward,
    Timer(Register),
    Resolve,
    Reject,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Limit(pub Bound, pub Register);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Bound {
    Value,
    Length,
}

#[derive(Clone, Copy)]
pub(super) enum Branch {
    Protect(Register),
    Catch,
    If(Register),
    Nullish(Register),
    Else,
    Loop(Option<Register>),
    Test(Register),
    Advance(Option<Register>),
    End,
    Label(crate::engine::types::NameId),
    Switch(u32),
    Select(u32, Option<Register>),
    Case(u32),
    Break(Option<crate::engine::types::NameId>),
    Continue(Option<crate::engine::types::NameId>),
}

#[derive(Clone, Copy)]
pub(super) enum Address {
    Module(LocalId),
    Captured(Register, super::LocalIdx),
    Enclose(Register, super::LocalIdx, bool),
}

#[derive(Clone, Copy)]
pub(super) struct Link {
    pub(super) address: Address,
    pub(super) local: Register,
    pub(super) read: bool,
    pub(super) write: bool,
}

#[derive(Clone, Copy)]
pub(super) struct Capture {
    pub(super) outer: Register,
    pub(super) inner: Register,
}

#[derive(Default)]
pub(super) struct Summary {
    pub(super) asynchronous: bool,
    pub(super) receives_this: bool,
    pub(super) dispatches: bool,
    pub(super) environment: Vec<Capture>,
    pub(super) links: Vec<Link>,
    pub(super) block: usize,
    /// Effects supplied by the caller before control reaches the body.
    pub(super) entry: usize,
    pub(super) bindings: Vec<super::bindings::Binding>,
    pub(super) contract: Option<super::root::Contract>,
    pub(super) requests: Vec<Ty>,
    pub(super) arity: u32,
    pub(super) rest: Option<Register>,
    #[cfg(test)]
    pub(super) locals: super::HashMap<LocalId, Register>,
    pub(super) effects: Vec<Effect>,
    pub(super) calls: Vec<Call>,
}
