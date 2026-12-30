use super::{FuncIdentity, NameId, PropertiesId, Ty, TyKind, TypeTable};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Label {
    Named(NameId),
    Status(bool),
}

pub(crate) type Branch = (Label, Option<Ty>);

#[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=> ensures out==(a@==b@)))]
pub(crate) fn same(a: &[u8], b: &[u8]) -> bool {
    let same = a == b;
    #[cfg(verus_keep_ghost)]
    proof_decl! { assert(same ==> a@ =~= b@); }
    same
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>ensures out==(self.spelling(name)==b"length"@)))]
    pub(crate) fn is_length(&self, name: NameId) -> bool {
        same(self.bytes(name), b"length")
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>ensures out@==self.spelling(name)))]
    pub(crate) fn bytes(&self, name: NameId) -> &[u8] {
        self.name_str(name).as_bytes()
    }

    fn case(&self, props: PropertiesId) -> Option<Branch> {
        let fields = self.object_slice(props);
        let mut tag = None;
        let mut data: Option<(&[u8], Ty)> = None;
        for i in 0..fields.len() {
            let field = fields[i];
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
        Some((label, payload))
    }

    pub(crate) fn disjoint_cases(&self, records: &[PropertiesId]) -> Option<Vec<Branch>> {
        let mut cases: Vec<Branch> = Vec::with_capacity(records.len());
        for i in 0..records.len() {
            let item = self.case(records[i])?;
            for j in 0..cases.len() {
                let previous = cases[j].0;
                if previous == item.0
                    || matches!(previous, Label::Named(_)) != matches!(item.0, Label::Named(_))
                {
                    return None;
                }
            }
            cases.push(item);
        }
        Some(cases)
    }
}
