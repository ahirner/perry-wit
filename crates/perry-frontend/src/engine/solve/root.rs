use crate::engine::types::{InstanceId, Ty, TypeListId};
use perry_input::Target;

pub(crate) enum ExportRoot {
    Function(InstanceId),
    Adapter {
        target: Target<InstanceId>,
        params: TypeListId,
        result: Ty,
    },
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == if direct {ExportRoot::Function(id)} else {ExportRoot::Adapter{target:Target::Function(id),params,result}}))]
pub(super) fn export_root(
    id: InstanceId,
    params: TypeListId,
    result: Ty,
    direct: bool,
) -> ExportRoot {
    if direct {
        ExportRoot::Function(id)
    } else {
        ExportRoot::Adapter {
            target: Target::Function(id),
            params,
            result,
        }
    }
}
