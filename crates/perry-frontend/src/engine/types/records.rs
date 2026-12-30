use super::Idx;
use super::TyKind;
use super::{NameId, ObjectProp, PropertiesId, Ty, TypeTable, unions};
use crate::engine::postings::Offsets;
use crate::engine::{HashMap, relation::OriginId};
use std::rc::Rc;

pub(crate) enum Filter<'a> {
    Any,
    Literal(Ty),
    Writes(&'a [Ty]),
}

pub(crate) type Columns = HashMap<usize, usize>;

struct Declaration {
    key: NameId,
    required: bool,
    rows: Offsets,
}

/// One directory per declaration. Only the name index survives into addressing.
struct Directory {
    keys: Rc<Columns>,
    groups: Vec<Declaration>,
}

pub(crate) struct Fields(HashMap<u32, Directory>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fields {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures forall |t| #[trigger] out.ready(t)))]
    pub(crate) fn new() -> Self {
        Self(HashMap::default())
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(dirs).ready(self),ensures
        final(dirs).ready(self),out.represents(self.data.props(p))))]
    fn directory<'a>(&self, dirs: &'a mut Fields, p: PropertiesId) -> &'a Directory {
        let id = p.0;
        if !dirs.0.contains_key(&id) {
            let fields = self.object_slice(p);
            let mut keys = Columns::default();
            keys.reserve(fields.len());
            let mut groups = Vec::<Declaration>::with_capacity(fields.len());
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant hash_map_inv(&keys),
                grouped(keys@,groups@,fields@.take(j as int))))]
            for j in 0..fields.len() {
                let key = fields[j].name;
                proof_decl! { let ghost m=keys@; let ghost g=groups@; }
                let id = *keys.entry(key.index()).or_insert(groups.len());
                if id == groups.len() {
                    groups.push(Declaration {
                        key,
                        required: false,
                        rows: Offsets::empty(),
                    });
                }
                let slot = &mut groups[id];
                slot.required |= !fields[j].optional;
                slot.rows.push(j);
                proof_decl! {
                    assert forall |n:NameId| #[trigger] positions(keys@,groups@,n)==if key==n{positions(m,g,n).push(j)}else{positions(m,g,n)} by {}
                }
            }
            dirs.0.insert(
                p.0,
                Directory {
                    keys: Rc::new(keys),
                    groups,
                },
            );
        }
        dirs.0.get(&id).unwrap()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(dirs).ready(self),ensures final(dirs).ready(self),
        out==needed(self.data.props(p),key)))]
    pub(crate) fn required(&self, dirs: &mut Fields, p: PropertiesId, key: NameId) -> bool {
        let d = self.directory(dirs, p);
        match d.keys.get(&key.index()) {
            Some(&i) => d.groups[i].required,
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(dirs).ready(self),ensures final(dirs).ready(self),
        hash_map_inv(&*out),forall |key:NameId| #[trigger] (*out)@.contains_key(key.at())==present(self.data.props(p),key)))]
    pub(crate) fn field_index(&self, dirs: &mut Fields, p: PropertiesId) -> Rc<Columns> {
        self.directory(dirs, p).keys.clone()
    }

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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(names).ready(self),
        ensures final(names).ready(self),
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
        let dir = self.directory(names, p);
        let offsets = match dir.keys.get(&name.index()) {
            Some(&id) => dir.groups[id].rows.as_slice(),
            None => &[],
        };
        proof_decl! {
            assert(offsets@==positions((*dir.keys)@,dir.groups@,name));
        }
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
}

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
    pub(crate) keys: Rc<Columns>,
}

impl Record {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.keyed(),ensures hash_map_inv(&*out),
        forall |n:NameId| #[trigger] (*out)@.contains_key(n.at())==self.has(n)))]
    pub(crate) fn columns(&self) -> Rc<Columns> {
        self.keys.clone()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires old(self).building(),terms@.len()>0,
        ensures ok==old(self).column(key).0,final(self).building(),
        forall |n| #[trigger] final(self).column(n)==if n==key && ok {
            (true,join(old(self).column(n).1,terms@.to_set(),child))
        }else{old(self).column(n)}
    ))]
    pub(crate) fn write(&mut self, key: NameId, terms: &[Ty], child: Option<Child>) -> bool {
        let Some(&j) = self.keys.get(&key.index()) else {
            return false;
        };
        self.fields[j].data.include(terms, child);
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.building(),
        ensures out==(forall |n| (#[trigger] self.column(n)).0 ==> self.column(n).1.0.len()>0)
    ))]
    pub(crate) fn complete(&self) -> bool {
        let gap = self.fields.iter().position(
            #[cfg_attr(verus_keep_ghost, verus_spec(missing=>ensures missing==(c.data.alternatives@.len()==0)))]
            |c:&Column| ->bool {c.data.alternatives.is_empty()}
        );
        proof_decl! {
            assert forall |i:int| 0<=i<self.width() implies
                ((#[trigger] self.fields@[i]).profile().0.len()==0) == (self.fields@[i].data.alternatives@.len()==0)
                by { self.fields@[i].data.alternatives@.lemma_cardinality_of_empty_set_is_0(); }
            if let Some(i)=gap {assert(self.column(self.fields@[i as int].name).0);}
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(dirs).ready(self),
        ensures final(dirs).ready(self),out.building(),
        forall |n| #[trigger] out.column(n)==(present(self.data.props(shape),n),empty())))]
    pub(crate) fn initial_columns(&self, shape: PropertiesId, dirs: &mut Fields) -> Record {
        let dir = self.directory(dirs, shape);
        let keys = dir.keys.clone();
        let mut fields = Vec::<Column>::with_capacity(dir.groups.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant fields@.len()==i,
            forall |j:int| 0<=j<i ==> {let c=#[trigger] fields@[j]; c.name==dir.groups@[j].key && c.data.valid() && c.data@==empty() && !c.readonly && c.required_through==1}))]
        for i in 0..dir.groups.len() {
            fields.push(Column {
                name: dir.groups[i].key,
                data: Cell::new(),
                readonly: false,
                required_through: 1,
            });
        }
        proof_decl! { assert(indexed(fields@,(*keys)@,|c:Column|c.name)); }
        Record {
            fields,
            rows: 1,
            keys,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.product(shapes@,out),out.keyed()))]
    pub(crate) fn merge_records(&self, shapes: &[PropertiesId]) -> Record {
        let mut positions = HashMap::<usize, usize>::default();
        let initial = match shapes.first() {
            Some(&p) => self.object_slice(p).len(),
            None => 0,
        };
        let mut fields = Vec::<Column>::with_capacity(initial);
        positions.reserve(initial);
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
                        data: Cell {
                            alternatives: Vec::new(),
                            child: None,
                        },
                        readonly: false,
                        required_through: 0,
                    });
                }
                let col = &mut fields[id];
                unions::extend(&mut col.data.alternatives, self.alternatives(&item.ty));
                col.readonly |= item.readonly;
                if !item.optional && col.required_through == i {
                    col.required_through = i + 1;
                }
            }
        }
        Record {
            fields,
            rows: shapes.len(),
            keys: Rc::new(positions),
        }
    }
}
