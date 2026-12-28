use crate::engine::types::{Decision, Ty, TypeListId};

#[derive(Clone, Copy)]
pub(super) struct Contract {
    pub(super) params: TypeListId,
    pub(super) result: Ty,
}

pub(super) enum Conversion {
    Identity,
    Adapt,
}

pub(super) struct ExportRoot {
    pub(super) result: Decision,
    pub(super) boundary: Option<(TypeListId, Conversion)>,
}
