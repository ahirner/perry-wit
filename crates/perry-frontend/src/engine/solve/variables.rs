use super::{CaptureOwner, IdxVec, Instance, InstanceId, LocId};
use crate::engine::types::{LocalAddress, LocalStorage};

pub(in crate::engine) fn location(
    from: CaptureOwner,
    instances: &IdxVec<InstanceId, Instance>,
    address: LocalAddress,
    collapsed: Option<LocId>,
) -> Option<LocId> {
    let slot = match address.storage {
        LocalStorage::Module(loc) => return Some(loc),
        LocalStorage::Activation(slot) => slot,
    };
    match from {
        CaptureOwner::Instance(id) => {
            let frame = &instances[id];
            if frame.template == address.owner {
                frame.activation.slot(slot)
            } else {
                location(frame.capture_owner, instances, address, collapsed)
            }
        }
        CaptureOwner::Template(..) => collapsed,
        CaptureOwner::None => None,
    }
}
