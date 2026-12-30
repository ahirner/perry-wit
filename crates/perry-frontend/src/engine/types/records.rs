use super::Idx;
use super::{NameId, ObjectProp, PropertiesId, Ty, TypeTable, unions};
use crate::engine::{HashMap, relation::OriginId};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) struct Child {
    pub(crate) origin: OriginId,
    pub(crate) ty: Ty,
}

pub(crate) struct Cell {
    alternatives: Vec<Ty>,
    child: Option<Child>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cell {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@.to_set()==self@.0))]
    pub(crate) fn alternatives(&self) -> &[Ty] {
        &self.alternatives
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures forall |c:Child| (out matches Some(x) && *x==c) <==>
        (!self@.1.contains(None) && #[trigger] self@.1.contains(Some(c)))))]
    pub(crate) fn child(&self) -> Option<&Child> {
        if self.alternatives.is_empty() {
            None
        } else {
            self.child.as_ref()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.valid(),out@==empty()))]
    pub(crate) fn new() -> Self {
        Self {
            alternatives: Vec::new(),
            child: None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(),terms@.len()>0,
        ensures final(self).valid(),final(self)@==join(old(self)@,terms@.to_set(),child)))]
    pub(crate) fn include(&mut self, terms: &[Ty], child: Option<Child>) {
        if self.alternatives.is_empty() {
            self.child = child;
        } else if self.child != child {
            self.child = None;
        }
        unions::extend(&mut self.alternatives, terms);
        proof_decl! {
            assert(terms@.to_set().contains(terms@[0]));
            assert(self.alternatives@.to_set().contains(terms@[0]));
            assert(self.alternatives@.len()>0);
            assert(self@.1 =~= join(old(self)@,terms@.to_set(),child).1);
        }
    }
}

pub(crate) struct Column {
    name: NameId,
    data: Cell,
    pub(crate) readonly: bool,
    required_through: usize,
}

impl Column {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.profile()))]
    pub(crate) fn cell(&self) -> &Cell {
        &self.data
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.key()))]
    pub(crate) fn name(&self) -> NameId {
        self.name
    }
}

pub(crate) struct Record {
    pub(crate) fields: Vec<Column>,
    pub(crate) rows: usize,
}

pub(crate) struct Columns {
    fields: Vec<Column>,
    positions: HashMap<usize, usize>,
}

#[derive(Clone, Copy)]
enum Input {
    Keys,
    Types,
}

impl Columns {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires old(self).valid(),terms@.len()>0,
        ensures ok==old(self).has(key),final(self).valid(),
          forall |n| #[trigger] final(self).has(n)==old(self).has(n) &&
              final(self).values(n)==if n==key && ok {join(old(self).values(n),terms@.to_set(),child)} else {old(self).values(n)}
    ))]
    pub(crate) fn write(&mut self, key: NameId, terms: &[Ty], child: Option<Child>) -> bool {
        let Some(&j) = self.positions.get(&key.index()) else {
            return false;
        };
        let col = &mut self.fields[j];
        col.data.include(terms, child);
        proof_decl! {
            assert forall |n:NameId| #[trigger] self.has(n) implies self.values(n)==
                if n==key {join(old(self).values(n),terms@.to_set(),child)} else {old(self).values(n)} by {
                if n==key {assert(self.values(n) =~= join(old(self).values(n),terms@.to_set(),child));}
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),ensures
        out matches Some(row) ==> row.exact(|n|self.has(n),|n|self.values(n)),
        out.is_some()==(forall |n| #[trigger] self.has(n) ==> self.values(n).0!=Set::<Ty>::empty())
    ))]
    pub(crate) fn finish(self) -> Option<Record> {
        if let Some(_i) = self.fields.iter().position(
            #[cfg_attr(verus_keep_ghost, verus_spec(missing=>ensures missing==(c.data.alternatives@.len()==0)))]
            |c:&Column| ->bool {c.data.alternatives.is_empty()}
        ) {
            proof_decl! {
                let ghost n=self.fields@[_i as int].name;
                assert(self.has(n)); assert(self.values(n)==empty());
            }
            return None;
        }
        let row = Record {
            fields: self.fields,
            rows: 1,
        };
        proof_decl! {
            assert forall |n:NameId| #[trigger] self.has(n) implies self.values(n).0!=Set::<Ty>::empty() by {
                let v=self.fields@[self.positions@[n.at()] as int].data.alternatives@;
                assert(v.len()>0); assert(v.contains(v[0])); assert(self.values(n).0.contains(v[0]));
            }
            assert(indexed(row.fields@,self.positions@));
            assert forall |n:NameId| #[trigger] row.has(n)==self.has(n) by {
                if self.has(n) {assert((|c:Column| c.key()==n)(row.fields@[self.positions@[n.at()] as int]));}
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
    #[cfg_attr(verus_keep_ghost, verus_spec(k=>ensures final(self).spelling(k)==vstd::utf8::encode_utf8(crate::names::spelling(name@,false).0)))]
    pub(super) fn wit_key(&mut self, name: &str) -> NameId {
        self.intern_name(&perry_contract::names::to_camel_case(name))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(p=>ensures p.name==name,p.ty==ty,p.optional==optional,!p.readonly))]
pub(super) fn wit_field(name: NameId, ty: Ty, optional: bool) -> ObjectProp {
    ObjectProp {
        name,
        ty,
        optional,
        readonly: false,
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.product(shapes@,out)))]
    pub(crate) fn merge_records(&self, shapes: &[PropertiesId]) -> Record {
        let columns = self.collect_columns(shapes, Input::Types);
        let row = Record {
            fields: columns.fields,
            rows: shapes.len(),
        };
        proof_decl! { assert(self.columns(shapes@,seq![],Input::Types,columns.positions@,row.fields@)); assert(self.product(shapes@,row)); }
        row
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.initial(self.data.props(shape))))]
    pub(crate) fn initial_columns(&self, shape: PropertiesId) -> Columns {
        let c = self.collect_columns(std::slice::from_ref(&shape), Input::Keys);
        proof_decl! {
            assert(c.valid());
            assert forall |n| #[trigger] c.has(n)==present(self.data.props(shape),n) && c.values(n)==empty() by {
                let f=|p:PropertiesId|present(self.data.props(p),n);
                assert(f(seq![shape][0])==f(shape));
                assert(c.values(n)==empty());
            }
        }
        c
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures hash_map_inv(&out.positions),
        self.columns(shapes@,seq![],mode,out.positions@,out.fields@)))]
    fn collect_columns(&self, shapes: &[PropertiesId], mode: Input) -> Columns {
        let mut positions = HashMap::<usize, usize>::default();
        let initial = match shapes.first() {
            Some(&p) => self.object_slice(p).len(),
            None => 0,
        };
        let mut fields = Vec::<Column>::with_capacity(initial);
        positions.reserve(initial);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant hash_map_inv(&positions),
            self.columns(shapes@.take(i as int),seq![],mode,positions@,fields@)))]
        for i in 0..shapes.len() {
            let input = self.object_slice(shapes[i]);
            proof_decl! { assert(input@.take(0) =~= seq![]); }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant hash_map_inv(&positions),
                self.columns(shapes@.take(i as int),input@.take(j as int),mode,positions@,fields@)))]
            for j in 0..input.len() {
                let item = input[j];
                let key = item.name;
                let id = *positions.entry(key.index()).or_insert(fields.len());
                if id == fields.len() {
                    fields.push(Column {
                        name: key,
                        data: Cell {
                            alternatives: Vec::new(),
                            child: None,
                        },
                        readonly: false,
                        required_through: 0,
                    });
                }
                let col = &mut fields[id];
                match mode {
                    Input::Keys => col.required_through = 1,
                    Input::Types => {
                        unions::extend(&mut col.data.alternatives, self.alternatives(&item.ty));
                        col.readonly |= item.readonly;
                        if !item.optional && col.required_through == i {
                            col.required_through = i + 1;
                        }
                    }
                }
            }
        }
        Columns { fields, positions }
    }
}
