use super::property::supplied;
use crate::engine::types::{Layout, Ty, TypeTable};

use super::PropertyCall;
impl PropertyCall {
    fn stores_argument(self, position: usize) -> bool {
        matches!(
            (self, position),
            (Self::MapSet | Self::SetAdd, 0) | (Self::MapSet, 1)
        )
    }

    pub(super) fn write_context(
        self,
        types: &TypeTable,
        receiver: Ty,
        inputs: &(Vec<Ty>, Option<usize>),
    ) -> Option<Ty> {
        let position = supplied(&inputs.0, inputs.1).1?;
        let Some(Layout::Collection { slots, .. }) = types.layout(receiver) else {
            return None;
        };
        if !self.stores_argument(position) {
            return None;
        }
        types.literal_context(*types.ty_slice(slots).get(position)?)
    }
}
