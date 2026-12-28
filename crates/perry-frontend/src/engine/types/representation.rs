use super::{CaptureOwner, FuncIdentity, Idx, PropertiesId, Ty, TyKind, TypeName, TypeTable};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) enum Label {
    Named(TypeName),
    Status(bool),
}

pub(crate) type Branch = (Label, Option<Ty>);

#[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==(a@==b@)))]
fn same(a: &[u8], b: &[u8]) -> bool {
    let same = a == b;
    proof_decl! { assert(same ==> a@ =~= b@); }
    same
}

impl FuncIdentity {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.erased(capture_free@)))]
    pub(crate) fn zero_sized(self, capture_free: &[bool]) -> bool {
        matches!(self.capture_owner, CaptureOwner::None)
            && capture_free
                .get(self.template.index())
                .copied()
                .unwrap_or(false)
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.erases(ty,capture_free@)))]
    pub(crate) fn is_zero_sized_func(&self, ty: Ty, capture_free: &[bool]) -> bool {
        matches!(self.kind(ty), TyKind::Func(f) if f.zero_sized(capture_free))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some((label,payload)) ==> self.encodes(self.data.props(props),free@,label,payload),
        out.is_some() == self.encodable(props,free@),
    ))]
    fn case(&self, props: PropertiesId, free: &[bool]) -> Option<Branch> {
        let fields = self.object_slice(props);
        proof_decl! { reveal_byteslit(b"tag"); reveal_byteslit(b"val"); reveal_byteslit(b"ok");
        reveal_byteslit(b"value"); reveal_byteslit(b"error"); }
        let mut tag = None;
        let mut data: Option<(&[u8], Ty)> = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.parts(fields@.take(i as int),free@,tag,data),
        ))]
        for i in 0..fields.len() {
            let field = fields[i];
            proof_decl! {
                assert(fields@.contains(field));
                assert(fields@.take(i+1) =~= fields@.take(i as int).push(field));
                assert(fields@.take(i+1).contains(field));
                assert forall |p| #[trigger] fields@.take(i as int).contains(p) implies fields@.take(i+1).contains(p) && fields@.contains(p) by {}
            }
            if self.is_zero_sized_func(field.ty, free) {
                continue;
            }
            if field.optional {
                return None;
            }
            let key = self.bytes(field.name);
            let label = if same(key, b"tag") {
                let TyKind::Literal(name) = self.kind(field.ty) else {
                    return None;
                };
                Label::Named(name)
            } else if same(key, b"ok") {
                let TyKind::BooleanLiteral(ok) = self.kind(field.ty) else {
                    return None;
                };
                Label::Status(ok)
            } else {
                if let Some((name, ty)) = data {
                    if !same(name, key) || ty != field.ty {
                        return None;
                    }
                }
                data = Some((key, field.ty));
                continue;
            };
            if let Some(previous) = tag {
                if previous != label {
                    return None;
                }
            }
            tag = Some(label);
        }
        proof_decl! { assert(fields@.take(fields@.len() as int)==fields@); }
        let label = tag?;
        let payload = if let Some((name, ty)) = data {
            let valid = match label {
                Label::Named(_) => same(name, b"val"),
                Label::Status(true) => same(name, b"value"),
                Label::Status(false) => same(name, b"error"),
            };
            if !valid {
                return None;
            }
            Some(ty)
        } else {
            None
        };
        proof_decl! { assert(self.encodes(fields@,free@,label,payload)); assert(self.tagged(props,free@,label)); }
        Some((label, payload))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out matches Some(cases) ==> cases@.len()==records@.len() && self.distinct_arms(records@,cases@,free@),
        self.distinct_tags(records@,free@) ==> out.is_some()
    ))]
    pub(crate) fn disjoint_cases(
        &self,
        records: &[PropertiesId],
        free: &[bool],
    ) -> Option<Vec<Branch>> {
        let mut cases: Vec<Branch> = Vec::with_capacity(records.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant cases@.len()==i,self.distinct_arms(records@,cases@,free@)))]
        for i in 0..records.len() {
            let item = self.case(records[i], free)?;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant forall |k:int| 0<=k<j ==> (#[trigger] cases@[k]).0.separate(item.0)))]
            for j in 0..cases.len() {
                let previous = cases[j].0;
                if previous == item.0
                    || matches!(previous, Label::Named(_)) != matches!(item.0, Label::Named(_))
                {
                    proof_decl! { assert(self.tagged(records@[j as int],free@,previous)); assert(self.tagged(records@[i as int],free@,item.0)); }
                    return None;
                }
            }
            cases.push(item);
        }
        Some(cases)
    }
}
