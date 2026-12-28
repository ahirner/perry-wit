use super::{
    BitSet, CaptureOwner, FuncIdentity, Idx, PropertiesId, Ty, TyKind, TypeTable, VariantCase,
};

impl FuncIdentity {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.erased(capture_free@)))]
    pub(crate) fn zero_sized(self, capture_free: &BitSet) -> bool {
        matches!(self.capture_owner, CaptureOwner::None)
            && capture_free.contains(self.template.index())
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.erases(ty,capture_free@)))]
    pub(crate) fn is_zero_sized_func(&self, ty: Ty, capture_free: &BitSet) -> bool {
        matches!(self.kind(ty), TyKind::Func(f) if f.zero_sized(capture_free))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some((label,payload)) ==> self.case_evidence(self.data.props(props), capture_free@, Some(label), payload),
        out.is_some() ==> self.total_arm(self.data.props(props), capture_free@),
    ))]
    pub(crate) fn variant_case(
        &self,
        props: PropertiesId,
        capture_free: &BitSet,
    ) -> Option<VariantCase> {
        let fields = self.object_slice(props);
        let mut tag = None;
        let mut payload = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.case_evidence(fields@.take(i as int), capture_free@, tag, payload),
            self.total_arm(fields@.take(i as int), capture_free@),
        ))]
        for i in 0..fields.len() {
            let field = fields[i];
            proof_decl! {
                let ghost seen = fields@.take(i+1);
                assert(seen =~= fields@.take(i as int).push(field));
                assert(seen.contains(field));
                assert forall |p| #[trigger] fields@.take(i as int).contains(p) implies seen.contains(p) by {}
            }
            if self.is_zero_sized_func(field.ty, capture_free) {
                continue;
            }
            if field.optional {
                return None;
            }
            let key = self.bytes(field.name);
            if key == b"tag" {
                let TyKind::Literal(name) = self.kind(field.ty) else {
                    return None;
                };
                tag = Some(name);
                proof_decl! { assert(key@==b"tag"@); }
            } else if key == b"val" {
                payload = Some(field.ty);
                proof_decl! { assert(key@==b"val"@); }
            } else {
                return None;
            }
        }
        proof_decl! { assert(fields@.take(fields@.len() as int)==fields@); }
        Some((tag?, payload))
    }
}
