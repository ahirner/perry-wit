use super::{NameId, PropertiesId, Ty, TyKind, TypeTable};
use crate::engine::types::{Aggregate, Fields, Filter};

impl TypeTable {
    fn fits_literal(&self, arm: Ty, writes: &[(NameId, Ty)]) -> bool {
        let TyKind::Fixed(Aggregate::Record(props)) = self.kind(arm) else {
            return false;
        };
        let mut fields = Fields::new();
        for i in 0..writes.len() {
            let (key, value) = writes[i];
            if self
                .find_field(&mut fields, props, i, key, Filter::Literal(value))
                .is_none()
            {
                return false;
            }
        }
        true
    }

    pub(crate) fn literal_context(
        &self,
        target: Ty,
        writes: &[(NameId, Ty)],
    ) -> Option<PropertiesId> {
        let options = match self.kind(target) {
            TyKind::Fixed(Aggregate::Record(props)) => return Some(props),
            TyKind::Union(span) => self.ty_slice(span),
            _ => return None,
        };
        let mut selected: Option<usize> = None;
        for i in 0..options.len() {
            if self.fits_literal(options[i], writes) {
                if selected.is_some() {
                    return None;
                }
                selected = Some(i);
            }
        }
        let i = selected?;
        match self.kind(options[i]) {
            TyKind::Fixed(Aggregate::Record(props)) | TyKind::Indexed { props, .. } => Some(props),
            _ => unreachable!(),
        }
    }
}
