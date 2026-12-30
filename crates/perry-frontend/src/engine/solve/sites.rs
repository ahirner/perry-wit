use super::property::supplied;
use crate::engine::types::{Layout, Ty, TypeTable};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Invocation {
    Boxed,
    /// A `runtime.ts` function boxed as a built-in member, whose body runs as source code does:
    /// it calls guest hooks, and its reflective reads are observed.
    Builtin,
    /// A directly called built-in member specialized to its source arguments.
    Member,
    Function,
}

impl Invocation {
    pub(super) fn runs_natively(self, runtime: bool) -> bool {
        runtime && !matches!(self, Self::Builtin | Self::Member)
    }

    /// Whether the instance is called through the boxed dispatcher, with dynamic arguments.
    pub(crate) fn boxed(self) -> bool {
        matches!(self, Self::Boxed | Self::Builtin)
    }
}

#[derive(Clone, Copy)]
pub(in crate::engine) enum PropertyCall {
    Get,
    Set,
    Assign,
    MapGet,
    MapSet,
    SetAdd,
}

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
