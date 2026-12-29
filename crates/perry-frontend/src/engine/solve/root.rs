use crate::engine::types::{Site, Ty, TypeListId};

#[derive(Clone, Copy)]
pub(super) struct Contract {
    pub(super) params: TypeListId,
    pub(super) result: Ty,
}

pub(super) enum Conversion {
    Identity,
    Adapt,
}

pub(super) struct FramePlan {
    pub(super) registers: Vec<Site>,
    pub(super) result: Site,
    pub(super) boundary: Option<(TypeListId, Conversion)>,
}
