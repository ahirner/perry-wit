use super::{CaptureOwner, IdxVec, Instance, InstanceId, TemplateId};

impl CaptureOwner {
    /// The activation that declares the variables of `owner` for code that runs here.
    #[cfg_attr(verus_keep_ghost, verus_spec(found => requires enclosed(instances@), depth(self) <= instances@.len(), ensures found == home(self, owner, instances@), decreases depth(self)))]
    pub(in crate::engine) fn home(
        self,
        owner: TemplateId,
        instances: &IdxVec<InstanceId, Instance>,
    ) -> Self {
        match self {
            Self::Instance(id) if instances[id].template != owner => {
                instances[id].capture_owner.home(owner, instances)
            }
            _ => self,
        }
    }
}
