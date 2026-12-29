use super::HashMap;
use super::Idx;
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

pub(crate) struct Column {
    pub(crate) name: NameId,
    pub(crate) alternatives: Vec<Ty>,
    pub(crate) readonly: bool,
    required_through: usize,
}

pub(crate) struct Record {
    pub(crate) fields: Vec<Column>,
    pub(crate) rows: usize,
}

impl Record {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires i<self.width(),ensures out==self.missing(i as int)))]
    pub(crate) fn optional(&self, i: usize) -> bool {
        self.fields[i].required_through < self.rows
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(p=>ensures final(self).spelling(p.name)==vstd::utf8::encode_utf8(crate::names::spelling(name@,false).0),
        p.ty==ty,p.optional==optional,!p.readonly))]
    pub(super) fn wit_field(&mut self, name: &str, ty: Ty, optional: bool) -> ObjectProp {
        let name = self.intern_name(&perry_contract::names::to_camel_case(name));
        ObjectProp {
            name,
            ty,
            optional,
            readonly: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.product(shapes@,out)))]
    pub(crate) fn merge_records(&self, shapes: &[PropertiesId]) -> Record {
        let mut positions = HashMap::<usize, usize>::default();
        let mut fields = Vec::<Column>::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant hash_map_inv(&positions),
            self.columns(shapes@.take(i as int),seq![],positions@,fields@)))]
        for i in 0..shapes.len() {
            let input = self.object_slice(shapes[i]);
            proof_decl! { assert(input@.take(0) =~= seq![]); }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant hash_map_inv(&positions),
                self.columns(shapes@.take(i as int),input@.take(j as int),positions@,fields@)))]
            for j in 0..input.len() {
                let item = input[j];
                let key = item.name;
                let id = *positions.entry(key.index()).or_insert(fields.len());
                if id == fields.len() {
                    fields.push(Column {
                        name: key,
                        alternatives: Vec::new(),
                        readonly: false,
                        required_through: 0,
                    });
                }
                let col = &mut fields[id];
                unions::extend(&mut col.alternatives, self.alternatives(&item.ty));
                col.readonly |= item.readonly;
                if !item.optional && col.required_through == i {
                    col.required_through = i + 1;
                }
            }
        }
        let out = Record {
            fields,
            rows: shapes.len(),
        };
        proof_decl! { assert(self.columns(shapes@,seq![],positions@,out.fields@)); assert(self.product(shapes@,out)); }
        out
    }
}
