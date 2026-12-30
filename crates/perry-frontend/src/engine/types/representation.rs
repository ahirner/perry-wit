use super::{FuncIdentity, NameId, PropertiesId, Ty, TyKind, TypeName, TypeTable};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) enum Label {
    Named(TypeName),
    Status(bool),
}

pub(crate) type Branch = (Label, Option<Ty>);

#[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==(a@==b@)))]
pub(crate) fn same(a: &[u8], b: &[u8]) -> bool {
    let same = a == b;
    proof_decl! { assert(same ==> a@ =~= b@); }
    same
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==(self.spelling(name)==b"length"@)))]
    pub(crate) fn is_length(&self, name: NameId) -> bool {
        same(self.bytes(name), b"length")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.spelling(name)))]
    pub(crate) fn bytes(&self, name: NameId) -> &[u8] {
        self.name_str(name).as_bytes()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some((label,payload)) ==> self.encodes(self.data.props(props),label,payload),
        out.is_some() == self.encodable(props),
    ))]
    fn case(&self, props: PropertiesId) -> Option<Branch> {
        let fields = self.object_slice(props);
        proof_decl! { reveal_byteslit(b"tag"); reveal_byteslit(b"val"); reveal_byteslit(b"ok");
        reveal_byteslit(b"value"); reveal_byteslit(b"error"); }
        let mut tag = None;
        let mut data: Option<(&[u8], Ty)> = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.parts(fields@.take(i as int),tag,match data {Some((k,t))=>Some((k@,t)),None=>None}),
        ))]
        for i in 0..fields.len() {
            let field = fields[i];
            proof_decl! { assert(fields@.take(i+1).contains(field)); }
            if matches!(self.kind(field.ty), TyKind::Func(FuncIdentity::Static(_))) {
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
        proof_decl! { assert(self.encodes(fields@,label,payload)); assert(self.tagged(props,label)); }
        Some((label, payload))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out matches Some(cases) ==> cases@.len()==records@.len() && self.distinct_arms(records@,cases@),
        self.distinct_tags(records@) ==> out.is_some()
    ))]
    pub(crate) fn disjoint_cases(&self, records: &[PropertiesId]) -> Option<Vec<Branch>> {
        let mut cases: Vec<Branch> = Vec::with_capacity(records.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant cases@.len()==i,self.distinct_arms(records@,cases@)))]
        for i in 0..records.len() {
            let item = self.case(records[i])?;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant forall |k:int| 0<=k<j ==> (#[trigger] cases@[k]).0.separate(item.0)))]
            for j in 0..cases.len() {
                let previous = cases[j].0;
                if previous == item.0
                    || matches!(previous, Label::Named(_)) != matches!(item.0, Label::Named(_))
                {
                    proof_decl! { assert(self.tagged(records@[j as int],previous)); assert(self.tagged(records@[i as int],item.0)); }
                    return None;
                }
            }
            cases.push(item);
        }
        Some(cases)
    }
}
