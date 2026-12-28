use super::Ty;

impl Ty {
    pub(crate) fn is_nullish_or_never(self) -> bool {
        self == Self::NEVER || self.absence().is_some()
    }

    pub(crate) fn absence(self) -> Option<perry_mir::Absence> {
        match self {
            Self::VOID => Some(perry_mir::Absence::Undefined),
            Self::NULL => Some(perry_mir::Absence::Null),
            _ => None,
        }
    }
}
