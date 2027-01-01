use super::{LocId, TemplateId};

#[derive(Clone, Copy, Debug)]
pub(crate) struct LocalAddress {
    pub(crate) owner: TemplateId,
    pub(crate) storage: LocalStorage,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum LocalStorage {
    Module(LocId),
    Activation(u32),
}
