use super::{NameId, PropertiesId, Ty, TyKind, TypeTable};
use crate::engine::types::{Aggregate, Fields, Filter};

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.fits(arm,writes@)))]
    fn fits_literal(&self, arm: Ty, writes: &[(NameId, Ty)]) -> bool {
        let TyKind::Fixed(Aggregate::Record(props)) = self.kind(arm) else {
            return false;
        };
        let mut fields = Fields::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            fields.ready(self),
            forall |j:int| 0<=j<i ==> self.permits(props,#[trigger] writes@[j])
        ))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.selects(target,writes@,out)))]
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
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            selected matches Some(j) ==> j<i && self.fits(options@[j as int],writes@),
            forall |j:int| 0<=j<i && self.fits(#[trigger] options@[j],writes@) ==> selected==Some(j as usize)
        ))]
        for i in 0..options.len() {
            if self.fits_literal(options[i], writes) {
                if selected.is_some() {
                    return None;
                }
                selected = Some(i);
            }
        }
        let i = selected?;
        proof_decl! { assert(self.sole(options@,writes@,i as int)); }
        match self.kind(options[i]) {
            TyKind::Fixed(Aggregate::Record(props)) | TyKind::Indexed { props, .. } => Some(props),
            _ => unreachable!(),
        }
    }
}
