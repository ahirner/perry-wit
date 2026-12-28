use super::{
    BitSet, CaptureOwner, FuncIdentity, Idx, PropertiesId, Ty, TyKind, TypeTable, VariantCase,
};

const TAG: [u8; 3] = [b't', b'a', b'g'];
const VALUE: [u8; 3] = [b'v', b'a', b'l'];
const OK: [u8; 2] = [b'o', b'k'];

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
        out.is_some() == self.encodable(props,capture_free@),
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
                assert(fields@.contains(field));
                assert forall |p| #[trigger] fields@.take(i as int).contains(p) implies seen.contains(p) by {}
            }
            if self.is_zero_sized_func(field.ty, capture_free) {
                continue;
            }
            if field.optional {
                return None;
            }
            let key = self.bytes(field.name);
            if key == &TAG {
                proof_decl! { assert(key@==TAG@); }
                let TyKind::Literal(name) = self.kind(field.ty) else {
                    return None;
                };
                tag = Some(name);
            } else if key == &VALUE {
                payload = Some(field.ty);
                proof_decl! { assert(key@==VALUE@); }
            } else {
                return None;
            }
        }
        proof_decl! {
            assert(fields@.take(fields@.len() as int)==fields@);
        }
        let tag = tag?;
        proof_decl! { assert(self.tagged(props,capture_free@,tag)); }
        Some((tag, payload))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out matches Some(cases) ==> cases@.len()==records@.len() && self.distinct_arms(records@,cases@,free@),
        self.distinct_tags(records@,free@) ==> out.is_some()
    ))]
    pub(crate) fn disjoint_cases(
        &self,
        records: &[PropertiesId],
        free: &BitSet,
    ) -> Option<Vec<VariantCase>> {
        let mut cases: Vec<VariantCase> = Vec::with_capacity(records.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant cases@.len()==i,self.distinct_arms(records@,cases@,free@)))]
        for i in 0..records.len() {
            let item = self.variant_case(records[i], free)?;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant forall |k:int| 0<=k<j ==> (#[trigger] cases@[k]).0!=item.0))]
            for j in 0..cases.len() {
                if cases[j].0 == item.0 {
                    proof_decl! { assert(self.tagged(records@[j as int],free@,item.0)); assert(self.tagged(records@[i as int],free@,item.0)); }
                    return None;
                }
            }
            cases.push(item);
        }
        Some(cases)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out.is_some() ==> forall |i:int| 0<=i<alternatives@.len() ==> self.required_ok(#[trigger] alternatives@[i])
    ))]
    pub(crate) fn result_payloads(
        &self,
        alternatives: &[PropertiesId],
        capture_free: &BitSet,
    ) -> Option<[Option<Ty>; 2]> {
        if alternatives.len() != 1 && alternatives.len() != 2 {
            return None;
        }
        let mut payloads = [None; 2];
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            forall |k:int| 0<=k<i ==> self.required_ok(#[trigger] alternatives@[k])
        ))]
        for i in 0..alternatives.len() {
            let fields = self.object_slice(alternatives[i]);
            let mut tagged = false;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant tagged ==> self.required_ok(alternatives@[i as int])))]
            for j in 0..fields.len() {
                let field = fields[j];
                if self.is_zero_sized_func(field.ty, capture_free) {
                    continue;
                }
                let key = self.bytes(field.name);
                if key == &OK && field.ty == Ty::BOOLEAN && !field.optional {
                    tagged = true;
                    proof_decl! { assert(key@==OK@); assert(fields@.contains(field)); }
                } else {
                    if alternatives.len() == 1 {
                        return None;
                    }
                    let slot = if key == b"value" {
                        0
                    } else if key == b"error" {
                        1
                    } else {
                        return None;
                    };
                    if payloads[slot].is_some() {
                        return None;
                    }
                    payloads[slot] = Some(field.ty);
                }
            }
            if !tagged {
                return None;
            }
        }
        Some(payloads)
    }
}
