use super::{Ty, TyKind, TypeTable};
use perry_mir::{domain::Values, join::Monotone};

impl Ty {
    /// An empty slot has no evidence against any contextual type.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self==Self::NEVER || self==Self::BOTTOM))]
    pub(crate) fn is_empty(self) -> bool {
        matches!(self, Self::BOTTOM | Self::NEVER)
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(s=>ensures s@==self.atoms(*ty)))]
    pub(crate) fn alternatives<'t>(&'t self, ty: &'t Ty) -> &'t [Ty] {
        if ty.is_empty() {
            return &[];
        }
        match self.kind(*ty) {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(ty),
        }
    }

    #[cfg(test)]
    pub(crate) fn values(&self, ty: Ty) -> Values {
        self.enclose(self.alternatives(&ty))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures self.envelope(variants@,variants@.len() as int,r)))]
    pub(super) fn enclose(&self, variants: &[Ty]) -> Values {
        let mut current = Values::EMPTY;
        #[cfg(verus_keep_ghost)]
        proof_decl! { crate::domain::bottom(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.envelope(variants@,i as int,current)))]
        for i in 0..variants.len() {
            let item = variants[i];
            let observation = self.kind(item).observation(item);
            current = current.join(observation);
        }
        current
    }
}
