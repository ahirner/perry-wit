use super::{BitSet, Idx};
use super::{NameId, ObjectProp, PropertiesId, Ty, TypeTable, unions};

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures located(fields@, name, found)))]
pub(super) fn field_index(fields: &[ObjectProp], position: usize, name: NameId) -> Option<usize> {
    if position != 0 && position < fields.len() && fields[position].name == name {
        return Some(position);
    }
    fields.iter().position(
        #[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (field.name == name)))]
        |field: &ObjectProp| -> bool { field.name == name },
    )
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.data.keys(shapes@,out@)))]
    fn field_names(&self, shapes: &[PropertiesId]) -> Vec<NameId> {
        let mut names = Vec::new();
        let mut seen = BitSet::default();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant indexed(names@,seen@),self.data.keys(shapes@.take(i as int),names@)))]
        for i in 0..shapes.len() {
            let fields = self.object_slice(shapes[i]);
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant indexed(names@,seen@),self.data.keys_in(shapes@.take(i as int),fields@.take(j as int),names@)))]
            for j in 0..fields.len() {
                let key = fields[j].name;
                if seen.insert(key.index()) {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { assert(!names@.contains(key)); }
                    names.push(key);
                }
            }
        }
        names
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures old(self).data.valid_shapes(shapes@) ==> old(self).data.product(final(self).data,shapes@,final(self).data.props(out))))]
    pub(crate) fn merge_records(&mut self, shapes: &[PropertiesId]) -> PropertiesId {
        let names = self.field_names(shapes);
        let mut fields = Vec::with_capacity(names.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant fields@.len()==i, old(self).data.unchanged(self.data),
            old(self).data.valid_shapes(shapes@) ==> old(self).data.columns(self.data,shapes@,names@,fields@)))]
        for i in 0..names.len() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prior=self.data; }
            let item = self.projected_field(shapes, names[i]);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                if old(self).data.valid_shapes(shapes@) {
                    old(self).data.append_field(prior,self.data,shapes@,names@,fields@,item);
                }
            }
            fields.push(item);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior=self.data; }
        let result = self.intern_properties(&fields);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            if old(self).data.valid_shapes(shapes@) {
                old(self).data.preserve_columns(prior,self.data,shapes@,names@,fields@);
            }
        }
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires ordered(old(terms)@), ensures ordered(final(terms)@),self.data.row(props,key,old(terms)@.to_set(),final(terms)@.to_set(),out)))]
    fn collect_field(&self, props: PropertiesId, key: NameId, terms: &mut Vec<Ty>) -> (bool, bool) {
        let fields = self.object_slice(props);
        let mut required = false;
        let mut readonly = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ordered(terms@),self.data.scanned(fields@.take(i as int),key,old(terms)@.to_set(),terms@.to_set(),required,readonly)))]
        for i in 0..fields.len() {
            let field = fields[i];
            if field.name == key {
                unions::extend(terms, self.alternatives(&field.ty));
                required |= !field.optional;
                readonly |= field.readonly;
            }
        }
        (required, readonly)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures old(self).data.column(shapes@,key,final(self).atoms(out.ty).to_set(),out.optional,out.readonly),out.name==key,
        old(self).data.unchanged(final(self).data), out.ty==Ty::NEVER || final(self).atoms(out.ty).to_set().contains(out.ty) || out.ty.0<final(self).data.count()))]
    pub(crate) fn projected_field(&mut self, shapes: &[PropertiesId], key: NameId) -> ObjectProp {
        let mut terms = Vec::new();
        std::mem::swap(&mut terms, &mut self.scratch);
        terms.clear();
        let mut optional = false;
        let mut readonly = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ordered(terms@),self.data.column(shapes@.take(i as int),key,terms@.to_set(),optional,readonly)))]
        for i in 0..shapes.len() {
            let (required, frozen) = self.collect_field(shapes[i], key, &mut terms);
            optional |= !required;
            readonly |= frozen;
        }
        let ty = self.intern_alternatives(&terms);
        self.scratch = terms;
        ObjectProp {
            name: key,
            ty,
            optional,
            readonly,
        }
    }
}
