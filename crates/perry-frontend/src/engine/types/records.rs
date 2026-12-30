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

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Declaration {
    key: NameId,
    required: bool,
    rows: Offsets,
}

/// One directory per declaration. Only the name index survives into addressing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Directory {
    keys: Rc<Columns>,
    groups: Vec<Declaration>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Fields(HashMap<u32, Directory>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fields {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures forall |t:&TypeTable| #[trigger] out.ready(t)))]
    pub(crate) fn new() -> Self {
        Self(HashMap::default())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(dirs).ready(self),
        ensures final(dirs).ready(self),out.represents(self.data.props(p))))]
    fn directory<'a>(&self, dirs: &'a mut Fields, p: PropertiesId) -> &'a Directory {
        let id = p.0;
        if !dirs.0.contains_key(&id) {
            let fields = self.object_slice(p);
            let mut keys = Columns::default();
            keys.reserve(fields.len());
            let mut groups = Vec::<Declaration>::with_capacity(fields.len());
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant hash_map_inv(&keys),
                indexed(keys@,groups@,fields@.take(j as int))))]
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
                    assert forall |k:NameId| #[trigger] positions(keys@,groups@,k)==if key==k {
                        positions(m,g,k).push(j)
                    } else { positions(m,g,k) } by {}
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(dirs).ready(self),
        ensures final(dirs).ready(self),out==needed(self.data.props(p),key)))]
    pub(crate) fn required(&self, dirs: &mut Fields, p: PropertiesId, key: NameId) -> bool {
        let d = self.directory(dirs, p);
        match d.keys.get(&key.index()) {
            Some(&i) => d.groups[i].required,
            None => false,
        }
    }
}

impl TypeTable {
    pub(crate) fn field_index(&self, dirs: &mut Fields, p: PropertiesId) -> Rc<Columns> {
        self.directory(dirs, p).keys.clone()
    }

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
        for i in 0..offsets.len() {
            let f = fields[offsets[i]];
            if self.allows(&test, f.ty) {
                return Some(f);
            }
        }
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Child {
    pub(crate) origin: OriginId,
    pub(crate) ty: Ty,
}

pub(crate) struct Cell {
    alternatives: Vec<Ty>,
    child: Option<Child>,
}

impl Cell {
    pub(crate) fn alternatives(&self) -> &[Ty] {
        &self.alternatives
    }

    pub(crate) fn child(&self) -> Option<&Child> {
        if self.alternatives.is_empty() {
            None
        } else {
            self.child.as_ref()
        }
    }

    pub(crate) fn new() -> Self {
        Self {
            alternatives: Vec::new(),
            child: None,
        }
    }

    pub(crate) fn include(&mut self, terms: &[Ty], child: Option<Child>) {
        if self.alternatives.is_empty() {
            self.child = child;
        } else if self.child != child {
            self.child = None;
        }
        unions::extend(&mut self.alternatives, terms);
    }
}

pub(crate) struct Column {
    name: NameId,
    data: Cell,
    pub(crate) readonly: bool,
    required_through: usize,
}

impl Column {
    pub(crate) fn cell(&self) -> &Cell {
        &self.data
    }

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
    pub(crate) fn columns(&self) -> Rc<Columns> {
        self.keys.clone()
    }

    pub(crate) fn write(&mut self, key: NameId, terms: &[Ty], child: Option<Child>) -> bool {
        let Some(&j) = self.keys.get(&key.index()) else {
            return false;
        };
        self.fields[j].data.include(terms, child);
        true
    }

    pub(crate) fn complete(&self) -> bool {
        let gap = self
            .fields
            .iter()
            .position(|c: &Column| -> bool { c.data.alternatives.is_empty() });
        gap.is_none()
    }

    pub(crate) fn optional(&self, i: usize) -> bool {
        self.fields[i].required_through < self.rows
    }
}

impl TypeTable {
    pub(super) fn wit_key(&mut self, name: &str) -> NameId {
        self.intern_name(&perry_contract::names::to_camel_case(name))
    }
}

pub(super) fn wit_field(name: NameId, ty: Ty, optional: bool) -> ObjectProp {
    ObjectProp {
        name,
        ty,
        optional,
        readonly: false,
    }
}

impl TypeTable {
    pub(crate) fn initial_columns(&self, shape: PropertiesId, dirs: &mut Fields) -> Record {
        let dir = self.directory(dirs, shape);
        let keys = dir.keys.clone();
        let mut fields = Vec::<Column>::with_capacity(dir.groups.len());
        for i in 0..dir.groups.len() {
            fields.push(Column {
                name: dir.groups[i].key,
                data: Cell::new(),
                readonly: false,
                required_through: 1,
            });
        }
        Record {
            fields,
            rows: 1,
            keys,
        }
    }

    pub(crate) fn merge_records(&self, shapes: &[PropertiesId]) -> Record {
        let mut positions = HashMap::<usize, usize>::default();
        let initial = match shapes.first() {
            Some(&p) => self.object_slice(p).len(),
            None => 0,
        };
        let mut fields = Vec::<Column>::with_capacity(initial);
        positions.reserve(initial);
        for i in 0..shapes.len() {
            let input = self.object_slice(shapes[i]);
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
