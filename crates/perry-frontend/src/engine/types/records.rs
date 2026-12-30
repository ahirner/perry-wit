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

pub(crate) type Columns = HashMap<usize, usize>;

#[derive(Clone, Copy)]
enum Input {
    Keys,
    Types,
}

impl Record {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires old(self).building(keys),terms@.len()>0,
        ensures ok==old(self).column(keys,key).0,final(self).building(keys),
        forall |n| #[trigger] final(self).column(keys,n)==if n==key && ok {
            (true,join(old(self).column(keys,n).1,terms@.to_set(),child))
        }else{old(self).column(keys,n)}
    ))]
    pub(crate) fn write(
        &mut self,
        keys: &Columns,
        key: NameId,
        terms: &[Ty],
        child: Option<Child>,
    ) -> bool {
        let Some(&j) = keys.get(&key.index()) else {
            return false;
        };
        self.fields[j].data.include(terms, child);
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.building(_keys),
        ensures out==(forall |n| (#[trigger] self.column(_keys,n)).0 ==> self.column(_keys,n).1.0.len()>0)
    ))]
    pub(crate) fn complete(&self, _keys: &Columns) -> bool {
        let gap = self.fields.iter().position(
            #[cfg_attr(verus_keep_ghost, verus_spec(missing=>ensures missing==(c.data.alternatives@.len()==0)))]
            |c:&Column| ->bool {c.data.alternatives.is_empty()}
        );
        proof_decl! {
            assert forall |i:int| 0<=i<self.width() implies
                ((#[trigger] self.fields@[i]).profile().0.len()==0) == (self.fields@[i].data.alternatives@.len()==0)
                by { self.fields@[i].data.alternatives@.lemma_cardinality_of_empty_set_is_0(); }
            if let Some(i)=gap {assert(self.column(_keys,self.fields@[i as int].name).0);}
        }
        gap.is_none()
    }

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
        self.collect_columns(shapes, Input::Types).0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.0.building(&out.1),
        forall |n| #[trigger] out.0.column(&out.1,n)==(present(self.data.props(shape),n),empty())))]
    pub(crate) fn initial_columns(&self, shape: PropertiesId) -> (Record, Columns) {
        let (row, keys) = self.collect_columns(std::slice::from_ref(&shape), Input::Keys);
        proof_decl! {
            assert forall |n| #[trigger] row.column(&keys,n)==(present(self.data.props(shape),n),empty()) by {
                let f=|p:PropertiesId|present(self.data.props(p),n);
                assert(f(seq![shape][0])==f(shape));
                assert(row.column(&keys,n).1==empty());
            }
        }
        (row, keys)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures hash_map_inv(&out.1),out.0.rows==shapes@.len(),
        self.columns(shapes@,seq![],mode,out.1@,out.0.fields@)))]
    fn collect_columns(&self, shapes: &[PropertiesId], mode: Input) -> (Record, Columns) {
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
        (
            Record {
                fields,
                rows: shapes.len(),
            },
            positions,
        )
    }
}
