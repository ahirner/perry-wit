use super::{CaptureOwner, IdxVec, Instance, InstanceId, TemplateId};

/// The activation that declares the variables of `owner` for code that runs here.
#[cfg_attr(verus_keep_ghost, verus_spec(found => requires enclosed(instances@), depth(from) <= instances@.len(), ensures found == home(from, owner, instances@), decreases depth(from)))]
pub(in crate::engine) fn declaring_owner(
    from: CaptureOwner,
    owner: TemplateId,
    instances: &IdxVec<InstanceId, Instance>,
) -> CaptureOwner {
    match from {
        CaptureOwner::Instance(id) if instances[id].template != owner => {
            declaring_owner(instances[id].capture_owner, owner, instances)
        }
        _ => from,
    }
}
