/// Each entry of a block or iteration has its own binding generation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    Activation,
    Iteration,
    Block,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Snapshot,
    Frame,
    Owner(u32),
    Shared,
    OnEscape,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Capture {
    pub slot: u32,
    pub scope: Scope,
    pub mode: Mode,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Home {
    Value,
    Local,
    Closure(u32),
    Environment,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access<T> {
    Read,
    Initialize(T),
    Assign(T),
    Expose,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operation<T> {
    Load,
    Init(T),
    Store(T),
    Retain,
    Promote,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Instruction<T> {
    pub slot: u32,
    pub scope: Scope,
    pub home: Home,
    pub op: Operation<T>,
}

impl Capture {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.home(exposed)))]
    pub fn home(self, exposed: bool) -> Home {
        match self.mode {
            Mode::Snapshot => Home::Value,
            Mode::Frame => Home::Local,
            Mode::Owner(id) => Home::Closure(id),
            Mode::OnEscape if !exposed => Home::Local,
            Mode::Shared | Mode::OnEscape => Home::Environment,
        }
    }

    /// The exposure bit belongs to the common handle, never to an individual observer.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.command(a,exposed)))]
    pub fn command<T>(self, a: Access<T>, exposed: bool) -> Instruction<T> {
        let op = match a {
            Access::Read => Operation::Load,
            Access::Initialize(v) => Operation::Init(v),
            Access::Assign(v) => Operation::Store(v),
            Access::Expose if !exposed && matches!(self.mode, Mode::OnEscape) => Operation::Promote,
            Access::Expose => Operation::Retain,
        };
        Instruction {
            slot: self.slot,
            scope: self.scope,
            home: self.home(exposed),
            op,
        }
    }
}
