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

impl<T> Arm<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.fits()))]
    fn compatible(&self) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant forall |j:int| 0 <= j < i ==> !(#[trigger] self.constraints@[j]).contradiction()))]
        for i in 0..self.constraints.len() {
            match self.constraints[i] {
                Constraint::Extra => return false,
                Constraint::Literal { expected, written } => {
                    if !written.is_empty() && written != expected {
                        return false;
                    }
                }
                Constraint::Unrestricted => {}
            }
        }
        true
    }
}

impl<T: Copy> Context<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.selects(out)))]
    pub(in crate::engine) fn fields(&self) -> Option<T> {
        let arms = match self {
            Self::Record(fields) => return Some(*fields),
            Self::Union(arms) => arms,
        };
        let mut selected: Option<usize> = None;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            selected matches Some(j) ==> j < i && arms@[j as int].fits(),
            forall |j:int| 0 <= j < i && (#[trigger] arms@[j]).fits() ==> selected == Some(j as usize)
        ))]
        for i in 0..arms.len() {
            if arms[i].compatible() {
                if selected.is_some() {
                    return None;
                }
                selected = Some(i);
            }
        }
        let index = selected?;
        proof_decl! { assert(sole(arms@,index as int)); }
        Some(arms[index].fields)
    }
}
