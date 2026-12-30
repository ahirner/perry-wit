/// Each entry of a block or iteration has its own binding generation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    Activation,
    Iteration(u32),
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
    pub reservation: Option<Reservation>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Reservation {
    pub enter: usize,
    pub initialize: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Installation {
    AtEntry(Reservation),
    Snapshot,
    AtDeclaration,
}

impl Capture {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        (out is Snapshot)==(self.mode is Snapshot),
        !(self.mode is Snapshot) ==> match self.reservation {
            Some(w)=>out==Installation::AtEntry(w),None=>out is AtDeclaration,
        }))]
    pub fn installation(self) -> Installation {
        match (self.mode, self.reservation) {
            (Mode::Snapshot, _) => Installation::Snapshot,
            (_, Some(window)) => Installation::AtEntry(window),
            (_, None) => Installation::AtDeclaration,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Field {
    Initialized,
    Value,
}

impl Field {
    #[cfg_attr(verus_keep_ghost, verus_spec(s=>ensures s@==if self is Value {"value"@}else{"initialized"@}))]
    pub fn name(self) -> &'static str {
        match self {
            Self::Initialized => "initialized",
            Self::Value => "value",
        }
    }
}

impl Installation {
    #[cfg_attr(verus_keep_ghost, verus_spec(s=>ensures s@==match self {
        Self::Snapshot=>seq![],
        Self::AtDeclaration=>seq![Field::Value],
        Self::AtEntry(_)=>seq![Field::Initialized,Field::Value],
    }))]
    pub fn fields(self) -> &'static [Field] {
        match self {
            Self::Snapshot => &[],
            Self::AtDeclaration => &[Field::Value],
            Self::AtEntry(_) => &[Field::Initialized, Field::Value],
        }
    }
}
