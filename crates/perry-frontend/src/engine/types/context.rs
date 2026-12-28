use super::{NameId, PropertiesId, Ty, TyKind, TypeTable};

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.fits(arm,writes@)))]
    fn fits_literal(&self, arm: Ty, writes: &[(NameId, Ty)]) -> bool {
        let TyKind::Object { props, index: None } = self.kind(arm) else {
            return false;
        };
        let fields = self.object_slice(props);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |j:int| 0<=j<i ==> self.permits(props,#[trigger] writes@[j])
        ))]
        for i in 0..writes.len() {
            let (key, value) = writes[i];
            if !fields.iter().any(
                #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==self.consistent(*f,(key,value))))]
                |f:&super::ObjectProp| -> bool {
                    f.name==key && (value.is_empty() || value==f.ty ||
                        !matches!(self.kind(f.ty),TyKind::Literal(_)|TyKind::BooleanLiteral(_)|TyKind::NumberLiteral(_)))
                }
            ) {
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
            TyKind::Object { props, index: None } => return Some(props),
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
            TyKind::Object { props, .. } => Some(props),
            _ => unreachable!(),
        }
    }
}
