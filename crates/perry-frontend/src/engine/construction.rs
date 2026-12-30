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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Edge<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires valid(links),ensures edge(c@,links,out)))]
    fn of(c: &'a Cell, links: Option<&'a Recipes>) -> Self {
        if let Some(graph) = links {
            if let Some(id) = c.child() {
                proof_decl! { assert(c@.1.contains(Some(*id))); }
                if let Some(Some(Checked::Projected(_))) = graph.get(&id.address()) {
                    return Self::Allocation(id);
                }
            }
        }
        Self::Alternatives(c.alternatives())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns readable(t,ty)))]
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

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Semantics;

pub(super) trait Interner: Semantics {
    type Error;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires c matches Constructor::Object(_,id,Some(h)) ==> id matches Some(k) && Self::reserved(t,k,h),
        ensures out matches Ok(h) ==> Self::contains(t,c,h) && (c matches Constructor::Object(_,_,Some(x)) ==> x==h)))]
    fn put(&mut self, t: &TypeTable, c: Constructor) -> Result<TypeHandle, Self::Error>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out matches Ok(h) ==> Self::reserved(t,id,h)))]
    fn reserve(&mut self, t: &TypeTable, id: Child) -> Result<TypeHandle, Self::Error>;
    fn invalid() -> Self::Error;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Product<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(b).valid(t,m),
        self matches Product::Joined(r,Some(g)) ==> g==m && r.scanned(old(b).local@.dom(),m,None),
        ensures out is Ok ==> old(b).stable(*final(b),t,m),out matches Ok(h) ==> self.built::<I>(t,id,h) && final(b).binds(id,h),decreases depth,4int))]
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
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(b).stable(*b,t,m),fields@.len()==j,self.prefix::<I>(t,fields@)))]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Body {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires hash_map_inv(m),hash_map_inv(v),self.scanned(v@.dom(),m,Some(done)),
        ensures match out {
            None=>self.scanned(v@.dom(),m,None),
            Some((k,n))=>n>done && !v@.contains_key(k.address()) && projected(m,*k) && self.scanned(v@.dom().insert(k.address()),m,Some(n)),
        }))]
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
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.scanned(v@.dom(),m,Some(i)),done<=i,decreases n-i))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I: Interner> Pool<I> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t,m),id is Some ==> body.scanned(old(self).local@.dom(),m,None),
        ensures out is Ok ==> old(self).stable(*final(self),t,m),out matches Ok(h) ==> built::<I>(t,*body,if id is Some{Some(m)}else{None},id,h) &&
            (body matches Body::Values(ts,_) && ts@.len()==0 ==> final(self).binds(id,h)),decreases depth,5int))]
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
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(self).stable(*self,t,m),variants@.len()==i,branches::<I>(t,cases@,variants@)))]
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
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(self).stable(*self,t,m),variants@.len()==i,tags_match(t,tags@,variants@,i as int)))]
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

pub(super) struct Signature {
    pub(super) params: Vec<TypeHandle>,
    pub(super) result: TypeHandle,
}

pub(super) struct Pool<I> {
    raw: I,
    known: HashMap<(u8, u32), TypeHandle>,
    local: HashMap<Address, Visit>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Storage {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.address()))]
    pub(super) fn address(&self) -> Option<(u8, u32)> {
        match self {
            Self::Fixed(Aggregate::Record(id)) => Some((1u8, id.0)),
            Self::Fixed(Aggregate::Tuple(id)) => Some((2u8, id.0)),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I: Interner> Pool<I> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures forall |t:&TypeTable,m:&Recipes| hash_map_inv(m) ==> #[trigger] out.sealed(t,m)))]
    pub(super) fn new(raw: I) -> Self {
        Self {
            raw,
            known: HashMap::default(),
            local: HashMap::default(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t,m),
        ensures out is Ok ==> old(self).stable(*final(self),t,m),out matches Ok(fs) ==> fs@.len()==ts@.len() && tuple::<I>(t,ts@,fs@),
        decreases depth,4int))]
    fn handles(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        ts: &[Ty],
        depth: u64,
    ) -> Result<Vec<TypeHandle>, I::Error> {
        let mut fields = Vec::with_capacity(ts.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(self).stable(*self,t,m),fields@.len()==i,tuple::<I>(t,ts@,fields@)))]
        for i in 0..ts.len() {
            fields.push(self.resolve(t, m, Edge::Type(ts[i]), depth)?);
        }
        Ok(fields)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).sealed(t,m),
        ensures out matches Ok(s) ==> final(self).sealed(t,m) && params@.len()<=slots && s.declared::<I>(t,params@,result)))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t,m),e matches Edge::Allocation(k) ==> old(self).local@.contains_key(k.address()) && projected(m,*k),
        ensures out is Ok ==> old(self).stable(*final(self),t,m),out matches Ok(h) ==> I::assigned(t,e,h) && final(self).answer(e,t,h),
        decreases depth,3int))]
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
                proof_decl! {I::link(t,*id,m,h);}
                return Ok(h);
            }
        };
        if depth == 0 {
            return Err(I::invalid());
        }
        let d = t.decide(terms, Need::Store);
        let present = self.base(t, m, &d.storage.present, depth - 1)?;
        let h = self.finish(t, present, t.wrapper(&d.storage))?;
        proof_decl! { assert(formed::<I>(t,m,d.storage.present,present)); I::bind(t,m,e,terms@,d,h); }
        if let Some(k) = key {
            self.known.insert(k, h);
        }
        Ok(h)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t,m),!(*s is Projected),
        ensures out is Ok ==> old(self).stable(*final(self),t,m),out matches Ok(h) ==> formed::<I>(t,m,*s,h),
        decreases depth,6int))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures final(self).local==old(self).local,final(self).known==old(self).known,
        out matches Ok(y) ==> (match absence { Some(a)=>I::contains(t,Constructor::Optional(readable(t,h),a),y),None=>y==h })))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).sealed(t,m),c.present matches Storage::Projected(root) ==> projected(m,root),
        ensures out is Ok ==> final(self).sealed(t,m),out matches Ok(h) ==> installed::<I>(t,m,*c,h)))]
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
        proof_decl! { assert(formed::<I>(t,m,c.present,h)); }
        self.finish(t, h, t.wrapper(c))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).sealed(t,m),projected(m,root),
        ensures out is Ok ==> final(self).sealed(t,m),
        out matches Ok(h) ==> completed::<I>(t,m,root,h)))]
    fn project(&mut self, t: &TypeTable, m: &Recipes, root: Child) -> Result<TypeHandle, I::Error> {
        if let Some(Visit::Done(h)) = self.local.get(&root.address()) {
            return Ok(*h);
        }
        let mut work = vec![(&root, 0usize)];
        self.local.insert(root.address(), Visit::Active);
        proof_decl! {
            vstd::set_lib::lemma_len_subset(self.local@.dom(),m@.dom());
            assert(work@.map_values(|p:(&Child,usize)|*p.0)[0]==root);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.valid(t,m),self.pending(work@),self.local@.contains_key(root.address()),
            forall |i:int| 0<=i<work@.len() ==> {
                let (k,n)=#[trigger] work@[i];
                m@.contains_key(k.address()) && (m@[k.address()] matches Some(Checked::Projected(b)) && b.scanned(self.local@.dom(),m,Some(n)))
            },
            work@.len()+old(self).local@.dom().len()<=self.local@.dom().len()<=m@.dom().len(),decreases m@.dom().len()-self.local@.dom().len(),work@.len()))]
        while !work.is_empty() {
            proof_decl! {let ghost stack=work@;}
            let (id, done) = work.pop().unwrap();
            let k = id.address();
            let Some(Some(Checked::Projected(b))) = m.get(&k) else {
                unreachable!()
            };
            proof_decl! { assert(stack==work@.push((id,done))); }
            if let Some((child, n)) = b.next(m, &self.local, done) {
                self.local.insert(child.address(), Visit::Active);
                work.push((id, n));
                work.push((child, 0));
            } else {
                let h = self.assemble(b, t, m, Some(*id), u32::MAX as u64 + 1)?;
                proof_decl! {assert(self.pending(stack));}
                self.local.insert(k, Visit::Done(h));
            }
            proof_decl! {
                assert(self.pending(work@));
                assert(self.valid(t,m));
                vstd::set_lib::lemma_len_subset(self.local@.dom(),m@.dom());
            }
        }
        match self.local.get(&root.address()) {
            Some(Visit::Done(h)) => Ok(*h),
            _ => unreachable!(),
        }
    }
}
