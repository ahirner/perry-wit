use super::types::{
    Aggregate, Body, Cell, Checked, Child, Label, NameId, Projection, PropertiesId, Record,
    Storage, Ty, TypeListId, TypeTable,
};
use perry_mir::{Carrier, Primitive};
use pliron::r#type::TypeHandle;

#[derive(Clone, Copy)]
pub(super) enum Product<'a> {
    Declared(PropertiesId),
    Joined(&'a Record, Option<&'a Projection>),
}

#[derive(Clone, Copy)]
pub(super) enum Edge<'a> {
    Type(Ty),
    Alternatives(&'a [Ty]),
    Allocation(&'a Projection, Child, &'a Body),
}

#[derive(Clone, Copy)]
pub(super) enum Shape<'a> {
    Known(TypeHandle),
    List(Edge<'a>, Option<&'a Projection>),
    Promise(Ty),
    Tuple(TypeListId),
    Object(Product<'a>),
    Cases(&'a [(Label, Option<Ty>)]),
    Values(&'a [Primitive], Option<Product<'a>>),
    Callable(bool),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Edge<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires valid(links),ensures edge(c@,links,out)))]
    fn of(c: &'a Cell, links: Option<&'a Projection>) -> Self {
        if let Some(graph) = links {
            if let Some(id) = c.child() {
                proof_decl! { assert(c@.1.contains(Some(id))); }
                if let Some(Some(Checked::Projected(body))) = graph.recipes.get(&id.address()) {
                    return Self::Allocation(graph, id, body);
                }
            }
        }
        Self::Alternatives(c.alternatives())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Product<'a> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.width(t)))]
    pub(super) fn len(self, t: &TypeTable) -> usize {
        match self {
            Self::Declared(id) => t.object_slice(id).len(),
            Self::Joined(row, _) => row.fields.len(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires i<self.width(t),self.ready(),ensures self.field_at(t,i as int,out)))]
    pub(super) fn field(self, t: &TypeTable, i: usize) -> (NameId, Edge<'a>, bool) {
        match self {
            Self::Declared(id) => {
                let p = t.object_slice(id)[i];
                (p.name, Edge::Type(p.ty), p.optional)
            }
            Self::Joined(row, links) => {
                let c = &row.fields[i];
                (c.name(), Edge::of(c.cell(), links), row.optional(i))
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Shape<'a> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires valid(links),ensures represents(*b,links,out)))]
    pub(super) fn body(b: &'a Body, links: Option<&'a Projection>) -> Self {
        match b {
            Body::List(c) => Self::List(Edge::of(c, links), links),
            Body::Cases(cases) => Self::Cases(cases),
            Body::Functions { environment, .. } => Self::Callable(*environment),
            Body::Values(tags, row) => {
                let fields = Product::Joined(row, links);
                if tags.is_empty() {
                    Self::Object(fields)
                } else {
                    Self::Values(tags, if row.rows == 0 { None } else { Some(fields) })
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires ready(s.present),ensures describes(*s,out),out.present.usable()))]
    pub(super) fn of(s: &'a Carrier<Storage>) -> Carrier<Self> {
        let present = match &s.present {
            Storage::Typed(h) => Self::Known(*h),
            Storage::Fixed(Aggregate::Array(item)) => Self::List(Edge::Type(*item), None),
            Storage::Fixed(Aggregate::Tuple(items)) => Self::Tuple(*items),
            Storage::Fixed(Aggregate::Record(props)) => Self::Object(Product::Declared(*props)),
            Storage::Promise(value, _) => Self::Promise(*value),
            Storage::Composite(b, g) => Self::body(b, g.as_ref()),
        };
        Carrier {
            present,
            absent: s.absent,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.projection()))]
    pub(super) fn projection(self) -> Option<&'a Projection> {
        match self {
            Self::Object(Product::Joined(_, g)) | Self::List(_, g) => g,
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires valid(self.projection()),ensures self.follows(t,i as int,out)))]
    pub(super) fn child(self, t: &TypeTable, i: usize) -> Option<Edge<'a>> {
        match self {
            Self::List(e, _) if i == 0 => Some(e),
            Self::Object(row) if i < row.len(t) => Some(row.field(t, i).1),
            _ => None,
        }
    }
}

pub(super) enum Constructor {
    List(TypeHandle),
    Promise(TypeHandle),
    Tuple(Vec<TypeHandle>),
    Object(Vec<(String, TypeHandle)>, Option<Child>),
    Cases(Vec<(Label, Option<TypeHandle>)>),
    Values(Vec<TypeHandle>),
    Callable(bool),
    Optional(TypeHandle, perry_mir::Absence),
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Dictionary;

pub(super) trait Interner: Dictionary {
    type Error;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out matches Ok(h) ==> Self::contains(t,c,h)))]
    fn put(&mut self, t: &TypeTable, c: Constructor) -> Result<TypeHandle, Self::Error>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out matches Ok(h) ==> Self::assigned(t,e,h)))]
    fn resolve(&mut self, t: &TypeTable, e: Edge<'_>) -> Result<TypeHandle, Self::Error>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires s.usable(),ensures out matches Ok(None) ==> s.projection() is None, out matches Ok(Some(h)) ==> defined::<Self>(t,s,h)))]
    fn get(&mut self, t: &TypeTable, s: Shape<'_>) -> Result<Option<TypeHandle>, Self::Error>;

    fn save(&mut self, s: Shape<'_>, h: TypeHandle);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Product<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.ready(),ensures out matches Ok(h) ==> self.built::<I>(t,id,h)))]
    fn build<I: Interner>(
        self,
        t: &TypeTable,
        id: Option<Child>,
        b: &mut I,
    ) -> Result<TypeHandle, I::Error> {
        let n = self.len(t);
        let mut fields = Vec::with_capacity(n);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant fields@.len()==i,self.prefix::<I>(t,fields@)))]
        for i in 0..n {
            let (name, e, optional) = self.field(t, i);
            let mut ty = b.resolve(t, e)?;
            if optional {
                ty = b.put(t, Constructor::Optional(ty, perry_mir::Absence::Undefined))?;
            }
            fields.push((t.name_str(name).to_owned(), ty));
        }
        b.put(t, Constructor::Object(fields, id))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Shape<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.usable(),ensures out matches Ok(h) ==> built::<I>(t,self,id,h)))]
    pub(super) fn build<I: Interner>(
        self,
        t: &TypeTable,
        id: Option<Child>,
        b: &mut I,
    ) -> Result<TypeHandle, I::Error> {
        let c = match self {
            Self::Known(h) => return Ok(h),
            Self::List(e, _) => Constructor::List(b.resolve(t, e)?),
            Self::Promise(ty) => Constructor::Promise(b.resolve(t, Edge::Type(ty))?),
            Self::Object(row) => return row.build(t, id, b),
            Self::Callable(env) => Constructor::Callable(env),
            Self::Tuple(id) => {
                let ts = t.ty_slice(id);
                let mut fields = Vec::with_capacity(ts.len());
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant fields@.len()==i,tuple::<I>(t,ts@,fields@)))]
                for i in 0..ts.len() {
                    fields.push(b.resolve(t, Edge::Type(ts[i]))?);
                }
                Constructor::Tuple(fields)
            }
            Self::Cases(cases) => {
                let mut variants = Vec::with_capacity(cases.len());
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant variants@.len()==i,branches::<I>(t,cases@,variants@)))]
                for i in 0..cases.len() {
                    let (name, payload) = cases[i];
                    let ty = match payload {
                        Some(x) => Some(b.resolve(t, Edge::Type(x))?),
                        None => None,
                    };
                    variants.push((name, ty));
                }
                Constructor::Cases(variants)
            }
            Self::Values(tags, row) => {
                let mut variants = Vec::with_capacity(tags.len());
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant variants@.len()==i,tags_match(t,tags@,variants@,i as int)))]
                for i in 0..tags.len() {
                    variants.push(t.primitive(tags[i]));
                }
                if let Some(fields) = row {
                    variants.push(fields.build(t, None, b)?);
                }
                Constructor::Values(variants)
            }
        };
        b.put(t, c)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires shape.present.usable(),ensures
    out matches Ok(h) ==> registered::<I>(t,shape,h)))]
pub(super) fn intern<I: Interner>(
    b: &mut I,
    t: &TypeTable,
    shape: Carrier<Shape<'_>>,
) -> Result<TypeHandle, I::Error> {
    let s = shape.present;
    let h = match b.get(t, s)? {
        Some(h) => h,
        None => {
            let h = s.build(t, None, b)?;
            b.save(s, h);
            h
        }
    };
    match shape.absent {
        Some(a) => b.put(t, Constructor::Optional(h, a)),
        None => Ok(h),
    }
}
