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

pub(crate) struct Columns {
    fields: Vec<Column>,
    positions: HashMap<usize, usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.initial(props@)))]
    pub(crate) fn new(props: &[ObjectProp]) -> Self {
        let mut c = Self {
            positions: HashMap::default(),
            fields: Vec::with_capacity(props.len()),
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            c.initial(props@.take(j as int))
        ))]
        for j in 0..props.len() {
            let name = props[j].name;
            proof_decl! { let ghost prev=c;assert(c.has(name)==c.positions@.contains_key(name.at())); }
            let at = *c.positions.entry(name.index()).or_insert(c.fields.len());
            if at == c.fields.len() {
                c.fields.push(Column {
                    name,
                    alternatives: Vec::new(),
                    readonly: false,
                    required_through: 1,
                });
            }
            proof_decl! {
                assert forall |i:int| 0<=i<c.fields@.len() implies {
                    let f=#[trigger] c.fields@[i];
                    c.has(f.name) && c.positions@[f.name.at()]==i && f.required_through==1 && ordered(f.alternatives@)
                } by { if i<prev.fields@.len() { assert(prev.fields@[i]==c.fields@[i]); } }
                assert forall |n:NameId| #[trigger] c.has(n) implies
                    c.positions@[n.at()]<c.fields@.len() && c.fields@[c.positions@[n.at()] as int].name==n by {
                    if n!=name {assert(prev.has(n));}
                }
                assert(c.valid());
                assert forall |n| #[trigger] c.has(n)==props@.take(j+1).any(|x:ObjectProp|x.name==n) &&
                    c.values(n)==ISet::<Ty>::empty() by {
                    assert(prev.has(n)==props@.take(j as int).any(|x:ObjectProp|x.name==n));
                    assert(c.values(n) =~= ISet::<Ty>::empty());
                }
            }
        }
        c
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires old(self).valid(),
        ensures ok==old(self).has(key),final(self).valid(),
          forall |n| #[trigger] final(self).has(n)==old(self).has(n) &&
              final(self).values(n)==if n==key && ok {old(self).values(n).union(terms@.to_set().to_iset())} else {old(self).values(n)}
    ))]
    pub(crate) fn write(&mut self, key: NameId, terms: &[Ty]) -> bool {
        let Some(&j) = self.positions.get(&key.index()) else {
            return false;
        };
        let col = &mut self.fields[j];
        unions::extend(&mut col.alternatives, terms);
        proof_decl! {
            assert forall |n:NameId| #[trigger] self.has(n) implies self.values(n)==
                if n==key {old(self).values(n).union(terms@.to_set().to_iset())} else {old(self).values(n)} by {
                if n==key {assert(self.values(n) =~= old(self).values(n).union(terms@.to_set().to_iset()));}
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),ensures
        out matches Some(row) ==> row.exact(|n|self.has(n),|n|self.values(n)),
        out.is_some()==(forall |n| #[trigger] self.has(n) ==> self.values(n)!=ISet::<Ty>::empty())
    ))]
    pub(crate) fn finish(self) -> Option<Record> {
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |j:int| 0<=j<i ==> (#[trigger] self.fields@[j]).alternatives@.len()>0
        ))]
        for i in 0..self.fields.len() {
            if self.fields[i].alternatives.is_empty() {
                proof_decl! {
                    let ghost n=self.fields@[i as int].name;
                    assert(self.has(n));
                    assert(self.values(n) =~= ISet::<Ty>::empty());
                }
                return None;
            }
        }
        proof_decl! {
            assert forall |n:NameId| #[trigger] self.has(n) implies self.values(n)!=ISet::<Ty>::empty() by {
                let v=self.fields@[self.positions@[n.at()] as int].alternatives@;
                assert(v.len()>0);
                assert(v.contains(v[0]));
                assert(self.values(n).contains(v[0]));
            }
        }
        let row = Record {
            fields: self.fields,
            rows: 1,
        };
        proof_decl! {
            assert forall |n| #[trigger] self.has(n)==row.fields@.any(|c:Column|c.name==n) by {
                if self.has(n) {
                     let j=self.positions@[n.at()] as int;
                     assert(0<=j<row.fields@.len() && row.fields@[j].name==n);
                     assert((|c:Column|c.name==n)(row.fields@[j]));
                } else {
                    assert forall |i:int| 0<=i<row.fields@.len() implies (#[trigger] row.fields@[i]).name!=n by {assert(self.has(row.fields@[i].name));}
                }
            }
            assert(row.exact(|n|self.has(n),|n|self.values(n)));
        }
        Some(row)
    }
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
