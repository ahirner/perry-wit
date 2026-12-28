use super::Ty;

#[derive(Clone, Copy)]
pub(in crate::engine) enum Constraint {
    Extra,
    Unrestricted,
    Literal { expected: Ty, written: Ty },
}

pub(in crate::engine) struct Arm<T> {
    pub(in crate::engine) fields: T,
    pub(in crate::engine) constraints: Vec<Constraint>,
}

pub(in crate::engine) enum Context<T> {
    Record(T),
    Union(Vec<Arm<T>>),
}

impl<T: Copy> Context<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.selects(out)))]
    pub(in crate::engine) fn fields(&self) -> Option<T> {
        match self {
            Self::Record(fields) => Some(*fields),
            Self::Union(_) => None,
        }
    }
}
