use super::{Ty, TyKind, TypeTable};
use perry_mir::{domain::Values, join::Monotone};

impl Ty {
    /// An empty slot has no evidence against any contextual type.
    pub(crate) fn is_empty(self) -> bool {
        matches!(self, Self::BOTTOM | Self::NEVER)
    }
}

impl TypeTable {
    pub(crate) fn alternatives<'t>(&'t self, ty: &'t Ty) -> &'t [Ty] {
        if ty.is_empty() {
            return &[];
        }
        match self.kind(*ty) {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(ty),
        }
    }

    pub(crate) fn values(&self, ty: Ty) -> Values {
        self.enclose(self.alternatives(&ty))
    }

    pub(super) fn enclose(&self, variants: &[Ty]) -> Values {
        let mut current = Values::EMPTY;
        for i in 0..variants.len() {
            let item = variants[i];
            let observation = self.kind(item).observation(item);
            let joined = current.join(observation);
            current = joined;
        }
        current
    }
}
