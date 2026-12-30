use super::types::{
    Aggregate, Body, Cell, Checked, Child, Label, Need, PropertiesId, Recipes, Record, Storage, Ty,
    TypeTable,
};
use crate::engine::HashMap;
use perry_mir::Carrier;
use pliron::r#type::TypeHandle;

#[derive(Clone, Copy)]
pub(super) enum Product<'a> {
    Declared(PropertiesId),
    Joined(&'a Record, Option<&'a Recipes>),
}

#[derive(Clone, Copy)]
pub(super) enum Edge<'a> {
    Type(Ty),
    Alternatives(&'a [Ty]),
    Allocation(&'a Child),
}

impl<'a> Edge<'a> {
    fn of(c: &'a Cell, links: Option<&'a Recipes>) -> Self {
        if let Some(graph) = links {
            if let Some(id) = c.child() {
                if let Some(Some(Checked::Projected(_))) = graph.get(&id.address()) {
                    return Self::Allocation(id);
                }
            }
        }
        Self::Alternatives(c.alternatives())
    }
}

fn absence_payload(t: &TypeTable, ty: TypeHandle) -> TypeHandle {
    let r = t.registers();
    if ty == r.integer { r.number } else { ty }
}

pub(super) enum Constructor {
    List(TypeHandle),
    Promise(TypeHandle),
    Tuple(Vec<TypeHandle>),
    Object(Vec<(String, TypeHandle)>, Option<Child>, Option<TypeHandle>),
    Cases(Vec<(Label, Option<TypeHandle>)>),
    Values(Vec<TypeHandle>),
    Optional(TypeHandle, perry_mir::Absence),
}

use std::marker::Sized as Semantics;

pub(super) trait Interner: Semantics {
    type Error;

    fn put(&mut self, t: &TypeTable, c: Constructor) -> Result<TypeHandle, Self::Error>;

    fn reserve(&mut self, t: &TypeTable, id: Child) -> Result<TypeHandle, Self::Error>;
    fn invalid() -> Self::Error;
}
impl Product<'_> {
    fn build<I: Interner>(
        self,
        t: &TypeTable,
        m: &Recipes,
        id: Option<Child>,
        b: &mut Pool<I>,
        depth: u64,
    ) -> Result<TypeHandle, I::Error> {
        let n = match self {
            Self::Declared(id) => t.object_slice(id).len(),
            Self::Joined(row, _) => row.fields.len(),
        };
        let mut fields = Vec::with_capacity(n);
        for j in 0..n {
            let (name, e, optional) = match self {
                Self::Declared(id) => {
                    let p = t.object_slice(id)[j];
                    (p.name, Edge::Type(p.ty), p.optional)
                }
                Self::Joined(row, links) => {
                    let c = &row.fields[j];
                    (c.name(), Edge::of(c.cell(), links), row.optional(j))
                }
            };
            let mut ty = b.resolve(t, m, e, depth)?;
            if optional {
                ty = b.finish(t, ty, Some(perry_mir::Absence::Undefined))?;
            }
            fields.push((t.name_str(name).to_owned(), ty));
        }
        let forward = match id {
            Some(k) => match b.local.get(&k.address()) {
                Some(Visit::Forward(h)) => Some(*h),
                _ => None,
            },
            None => None,
        };
        b.raw.put(t, Constructor::Object(fields, id, forward))
    }
}

impl Body {
    fn next<'a>(
        &'a self,
        m: &'a Recipes,
        v: &HashMap<Address, Visit>,
        done: usize,
    ) -> Option<(&'a Child, usize)> {
        let n = match self {
            Self::Values(_, r) => r.fields.len(),
            Self::List(_) | Self::Promise(_) => 1,
            Self::Cases(_) => 0,
        };
        let mut i = done;
        while i < n {
            let c = match self {
                Self::Values(_, r) => r.fields[n - i - 1].cell(),
                Self::List(c) | Self::Promise(c) => c,
                Self::Cases(_) => unreachable!(),
            };
            match Edge::of(c, Some(m)) {
                Edge::Allocation(k) if !v.contains_key(&k.address()) => return Some((k, i + 1)),
                _ => {}
            }
            i += 1;
        }
        None
    }
}
impl<I: Interner> Pool<I> {
    fn assemble(
        &mut self,
        body: &Body,
        t: &TypeTable,
        m: &Recipes,
        id: Option<Child>,
        depth: u64,
    ) -> Result<TypeHandle, I::Error> {
        let links = if id.is_some() { Some(m) } else { None };
        let c = match body {
            Body::List(c) | Body::Promise(c) => {
                let edge = Edge::of(c, links);
                let h = self.resolve(t, m, edge, depth)?;
                if matches!(body, Body::List(_)) {
                    Constructor::List(absence_payload(t, h))
                } else {
                    Constructor::Promise(h)
                }
            }
            Body::Cases(cases) => {
                let mut variants = Vec::with_capacity(cases.len());
                for i in 0..cases.len() {
                    let (name, payload) = cases[i];
                    let ty = match payload {
                        Some(x) => Some(self.resolve(t, m, Edge::Type(x), depth)?),
                        None => None,
                    };
                    variants.push((name, ty));
                }
                Constructor::Cases(variants)
            }
            Body::Values(tags, row) => {
                let fields = Product::Joined(row, links);
                if tags.is_empty() {
                    return fields.build(t, m, id, self, depth);
                }
                let mut variants = Vec::with_capacity(tags.len());
                for i in 0..tags.len() {
                    variants.push(t.primitive(tags[i]));
                }
                if row.rows > 0 {
                    variants.push(fields.build(t, m, None, self, depth)?);
                }
                Constructor::Values(variants)
            }
        };
        self.raw.put(t, c)
    }
}

type Address = ((u32, u32), u64);

#[derive(Clone, Copy)]
enum Visit {
    Active,
    Forward(TypeHandle),
    Done(TypeHandle),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Signature {
    pub(super) params: Vec<TypeHandle>,
    pub(super) result: TypeHandle,
}

pub(super) struct Pool<I> {
    raw: I,
    known: HashMap<(u8, u32), TypeHandle>,
    local: HashMap<Address, Visit>,
}

impl Storage {
    pub(super) fn address(&self) -> Option<(u8, u32)> {
        match self {
            Self::Fixed(Aggregate::Record(id)) => Some((1u8, id.0)),
            Self::Fixed(Aggregate::Tuple(id)) => Some((2u8, id.0)),
            _ => None,
        }
    }
}

impl<I: Interner> Pool<I> {
    pub(super) fn new(raw: I) -> Self {
        Self {
            raw,
            known: HashMap::default(),
            local: HashMap::default(),
        }
    }

    fn handles(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        ts: &[Ty],
        depth: u64,
    ) -> Result<Vec<TypeHandle>, I::Error> {
        let mut fields = Vec::with_capacity(ts.len());
        for i in 0..ts.len() {
            fields.push(self.resolve(t, m, Edge::Type(ts[i]), depth)?);
        }
        Ok(fields)
    }

    pub(super) fn signature(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        params: &[Ty],
        result: Ty,
        slots: usize,
    ) -> Result<Signature, I::Error> {
        if params.len() > slots {
            return Err(I::invalid());
        }
        let params = self.handles(t, m, params, u32::MAX as u64 + 1)?;
        let result = self.resolve(t, m, Edge::Type(result), u32::MAX as u64 + 1)?;
        Ok(Signature { params, result })
    }

    fn resolve(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        e: Edge<'_>,
        depth: u64,
    ) -> Result<TypeHandle, I::Error> {
        let mut key = None;
        let ty;
        let terms = match e {
            Edge::Type(id) => {
                let k = (0u8, id.0);
                if let Some(h) = self.known.get(&k) {
                    return Ok(*h);
                }
                key = Some(k);
                ty = id;
                t.alternatives(&ty)
            }
            Edge::Alternatives(xs) => xs,
            Edge::Allocation(id) => {
                let h = match self.local.get(&id.address()) {
                    Some(Visit::Done(h)) | Some(Visit::Forward(h)) => *h,
                    Some(Visit::Active) => {
                        let Some(Some(Checked::Projected(b))) = m.get(&id.address()) else {
                            unreachable!()
                        };
                        match &**b {
                            Body::List(_) => t.dynamic(),
                            Body::Values(tags, _) if tags.is_empty() => {
                                let h = self.raw.reserve(t, *id)?;
                                self.local.insert(id.address(), Visit::Forward(h));
                                h
                            }
                            _ => return Err(I::invalid()),
                        }
                    }
                    None => unreachable!(),
                };
                return Ok(h);
            }
        };
        if depth == 0 {
            return Err(I::invalid());
        }
        let d = t.decide(terms, Need::Store);
        let present = self.base(t, m, &d.storage.present, depth - 1)?;
        let h = self.finish(t, present, t.wrapper(&d.storage))?;
        if let Some(k) = key {
            self.known.insert(k, h);
        }
        Ok(h)
    }

    fn base(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        s: &Storage,
        depth: u64,
    ) -> Result<TypeHandle, I::Error> {
        let key = s.address();
        if let Some(k) = key {
            if let Some(h) = self.known.get(&k) {
                return Ok(*h);
            }
        }
        let h = match s {
            Storage::Typed(h) => *h,
            Storage::Fixed(Aggregate::Array(item)) => {
                let x = self.resolve(t, m, Edge::Type(*item), depth)?;
                self.raw.put(t, Constructor::List(absence_payload(t, x)))?
            }
            Storage::Fixed(Aggregate::Tuple(items)) => {
                let fields = self.handles(t, m, t.ty_slice(*items), depth)?;
                self.raw.put(t, Constructor::Tuple(fields))?
            }
            Storage::Fixed(Aggregate::Record(id)) => {
                Product::Declared(*id).build(t, m, None, self, depth)?
            }
            Storage::Promise(value, _) => {
                let x = self.resolve(t, m, Edge::Type(*value), depth)?;
                self.raw.put(t, Constructor::Promise(x))?
            }
            Storage::Composite(body) => self.assemble(body, t, m, None, depth)?,
            Storage::Projected(_) => return Err(I::invalid()),
        };
        if let Some(k) = key {
            self.known.insert(k, h);
        }
        Ok(h)
    }

    fn finish(
        &mut self,
        t: &TypeTable,
        h: TypeHandle,
        absence: Option<perry_mir::Absence>,
    ) -> Result<TypeHandle, I::Error> {
        match absence {
            Some(a) => self
                .raw
                .put(t, Constructor::Optional(absence_payload(t, h), a)),
            None => Ok(h),
        }
    }

    pub(super) fn intern(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        c: &Carrier<Storage>,
    ) -> Result<TypeHandle, I::Error> {
        let h = match &c.present {
            Storage::Projected(root) => self.project(t, m, *root)?,
            _ => self.base(t, m, &c.present, u32::MAX as u64 + 1)?,
        };
        self.finish(t, h, t.wrapper(c))
    }

    fn project(&mut self, t: &TypeTable, m: &Recipes, root: Child) -> Result<TypeHandle, I::Error> {
        if let Some(Visit::Done(h)) = self.local.get(&root.address()) {
            return Ok(*h);
        }
        let mut work = vec![(&root, 0usize)];
        self.local.insert(root.address(), Visit::Active);
        while !work.is_empty() {
            let (id, done) = work.pop().unwrap();
            let k = id.address();
            let Some(Some(Checked::Projected(b))) = m.get(&k) else {
                unreachable!()
            };
            if let Some((child, n)) = b.next(m, &self.local, done) {
                self.local.insert(child.address(), Visit::Active);
                work.push((id, n));
                work.push((child, 0));
            } else {
                let h = self.assemble(b, t, m, Some(*id), u32::MAX as u64 + 1)?;
                self.local.insert(k, Visit::Done(h));
            }
        }
        match self.local.get(&root.address()) {
            Some(Visit::Done(h)) => Ok(*h),
            _ => unreachable!(),
        }
    }
}
