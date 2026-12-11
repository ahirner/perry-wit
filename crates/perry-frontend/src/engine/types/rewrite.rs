use super::{Ty, TyKind, TypeListId, TypeTable};

pub(in crate::engine) trait TypeContext {
    fn types(&mut self) -> &mut TypeTable;

    fn try_map_children<E>(
        &mut self,
        ty: Ty,
        mut map: impl FnMut(&mut Self, Ty) -> Result<Ty, E>,
    ) -> Result<Ty, E> {
        let original = self.types().kind(ty);
        let mut kind = original;
        if let TyKind::Object { props, .. } | TyKind::Signature { params: props, .. } = &mut kind {
            let mut fields = self.types().object_slice(*props).to_vec();
            for field in &mut fields {
                field.ty = map(self, field.ty)?;
            }
            *props = self.types().intern_properties(&fields);
        }
        match &mut kind {
            TyKind::Array(inner)
            | TyKind::Promise(inner, _)
            | TyKind::Signature { result: inner, .. } => *inner = map(self, *inner)?,
            TyKind::Object {
                index: Some(index), ..
            } => *index = map(self, *index)?,
            TyKind::Tuple(span) | TyKind::Union(span) | TyKind::Generic { args: span, .. } => {
                let mut items = self.types().ty_slice(*span).to_vec();
                for item in &mut items {
                    *item = map(self, *item)?;
                }
                let types = self.types();
                if items == types.ty_slice(*span) {
                    return Ok(ty);
                }
                if matches!(original, TyKind::Union(_)) {
                    return Ok(types.union(&items));
                }
                *span = TypeListId::intern(&mut types.members, &items);
            }
            _ => {}
        }
        Ok(if original == kind {
            ty
        } else if let Some(loc) = self.types().tracked_array(ty)
            && let TyKind::Array(inner) = kind
        {
            self.types().tracked_array_ty(inner, loc)
        } else {
            self.types().intern_kind(kind)
        })
    }
}

impl TypeContext for TypeTable {
    fn types(&mut self) -> &mut TypeTable {
        self
    }
}

impl TypeTable {
    /// The storage that the explicit annotation `ty` of a local binding names. The solver infers
    /// a bare `any` and the element of a bare `any[]` from what the binding stores; an `any`
    /// anywhere else outside a function type holds any value, as `unknown` does.
    pub(in crate::engine) fn local_annotation(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Open | TyKind::Array(Ty::OPEN) => ty,
            _ => self.dynamic_any(ty),
        }
    }

    fn dynamic_any(&mut self, ty: Ty) -> Ty {
        if ty == Ty::OPEN {
            return Ty::DYNAMIC;
        }
        if !self.is_open(ty) || matches!(self.kind(ty), TyKind::Signature { .. }) {
            return ty;
        }
        let Ok(ty) = self.try_map_children(ty, |types, child| {
            Ok::<_, std::convert::Infallible>(types.dynamic_any(child))
        });
        ty
    }
}
