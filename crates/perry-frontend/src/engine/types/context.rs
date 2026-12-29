use super::{HashMap, Idx, NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};
use crate::engine::postings::Offsets;
use crate::engine::types::Aggregate;

pub(crate) enum Filter<'a> {
    Any,
    Literal(Ty),
    Writes(&'a [Ty]),
}

/// A batch of writes usually follows declaration order. Index the shape on the first miss.
pub(crate) struct Fields(HashMap<usize, Offsets>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fields {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures forall |s| #[trigger] out.ready(s)))]
    pub(crate) fn new() -> Self {
        Self(HashMap::default())
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns test.accepts(self,ty)))]
    fn allows(&self, test: &Filter<'_>, ty: Ty) -> bool {
        match test {
            Filter::Any => true,
            Filter::Writes(values) => self.covers(ty, values),
            Filter::Literal(value) => {
                value.is_empty()
                    || *value == ty
                    || !matches!(
                        self.kind(ty),
                        TyKind::Literal(_) | TyKind::BooleanLiteral(_) | TyKind::NumberLiteral(_)
                    )
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(names).ready(self.data.props(p)),
        ensures final(names).ready(self.data.props(p)),
            out matches Some(x) ==> self.data.props(p).contains(x) && x.name==name && test.accepts(self,x.ty),
            out.is_some()==(exists |f:ObjectProp| #[trigger] self.data.props(p).contains(f) && f.name==name && test.accepts(self,f.ty))))]
    pub(crate) fn find_field(
        &self,
        names: &mut Fields,
        p: PropertiesId,
        pos: usize,
        name: NameId,
        test: Filter<'_>,
    ) -> Option<ObjectProp> {
        let fields = self.object_slice(p);
        if pos < fields.len() && fields[pos].name == name && self.allows(&test, fields[pos].ty) {
            return Some(fields[pos]);
        }
        if names.0.is_empty() {
            names.0.reserve(fields.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant hash_map_inv(&names.0),names.grouped(fields@.take(j as int))))]
            for j in 0..fields.len() {
                proof_decl! { let ghost before=*names; }
                let key = fields[j].name;
                names
                    .0
                    .entry(key.index())
                    .or_insert(Offsets::empty())
                    .push(j);
                proof_decl! {
                    assert forall |k| #[trigger] names.group(fields@.take(j+1),k) by {
                        assert(before.group(fields@.take(j as int),k));
                        assert(!before.positions(k).contains(j));
                    }
                }
            }
        }
        proof_decl! { assert(names.group(fields@,name)); }
        let offsets = match names.0.get(&name.index()) {
            Some(v) => v.as_slice(),
            None => &[],
        };
        proof_decl! { assert(offsets@==names.positions(name)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            forall |j:int| 0<=j<i ==> !test.accepts(self,fields@[#[trigger] offsets@[j] as int].ty)
        ))]
        for i in 0..offsets.len() {
            proof_decl! { assert(offsets@.contains(offsets@[i as int])); }
            let f = fields[offsets[i]];
            if self.allows(&test, f.ty) {
                return Some(f);
            }
        }
        proof_decl! {
            assert forall |f:ObjectProp| #[trigger] fields@.contains(f) && f.name==name implies !test.accepts(self,f.ty) by {
                let j=fields@.index_of(f);
                assert(offsets@.contains(j as usize));
                assert(offsets@[offsets@.index_of(j as usize)]==j);
            }
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.fits(arm,writes@)))]
    fn fits_literal(&self, arm: Ty, writes: &[(NameId, Ty)]) -> bool {
        let TyKind::Fixed(Aggregate::Record(props)) = self.kind(arm) else {
            return false;
        };
        let mut fields = Fields::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            fields.ready(self.data.props(props)),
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
