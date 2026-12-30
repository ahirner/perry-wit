use super::types::{
    Aggregate, Body, Cell, Checked, Child, Label, NameId, Need, PropertiesId, Recipes, Record,
    Storage, Ty, TypeTable,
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
    Allocation(Child),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Edge<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires valid(links),ensures edge(c@,links,out)))]
    fn of(c: &'a Cell, links: Option<&'a Recipes>) -> Self {
        if let Some(graph) = links {
            if let Some(id) = c.child() {
                proof_decl! { assert(c@.1.contains(Some(id))); }
                if let Some(Some(Checked::Projected(_))) = graph.get(&id.address()) {
                    return Self::Allocation(id);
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

#[cfg_attr(verus_keep_ghost,verus_spec(requires hash_map_inv(m),
    ensures extension(old(work)@,final(work)@),
        sent(*b,m,final(work)@,old(work)@.len()-1,-1)))]
fn enqueue(b: &Body, m: &Recipes, work: &mut Vec<(Child, bool)>) {
    match b {
        Body::List(cell) | Body::Promise(cell) => {
            if let Edge::Allocation(child) = Edge::of(cell, Some(m)) {
                work.push((child, false));
            }
        }
        Body::Values(_, row) =>
        {
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant extension(old(work)@,work@),
                sent(*b,m,work@,old(work)@.len()-1,i as int)))]
            for i in 0..row.fields.len() {
                if let Edge::Allocation(child) = Edge::of(row.fields[i].cell(), Some(m)) {
                    work.push((child, false));
                }
            }
        }
        _ => {}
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(b).valid(t,m),self.ready(),self.supplied(old(b).local@,m),ensures out is Ok ==> old(b).stable(*final(b),t,m),out matches Ok(h) ==> self.built::<I>(t,id,h) && old(b).binds(id,h),decreases depth,4int))]
    fn build<I: Interner>(
        self,
        t: &TypeTable,
        m: &Recipes,
        id: Option<Child>,
        b: &mut Pool<I>,
        depth: u64,
    ) -> Result<TypeHandle, I::Error> {
        let n = self.len(t);
        let mut fields = Vec::with_capacity(n);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(b).stable(*b,t,m),fields@.len()==i,self.prefix::<I>(t,fields@)))]
        for i in 0..n {
            let (name, e, optional) = self.field(t, i);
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(b).valid(t,m),
        id is Some ==> (forall |i:int,k:Child| #[trigger] needs(*self,m,i,k) ==> available(old(b).local@,m,k)),
        ensures out is Ok ==> old(b).stable(*final(b),t,m),out matches Ok(h) ==> built::<I>(t,*self,if id is Some{Some(m)}else{None},id,h) &&
            (self matches Body::Values(ts,_) && ts@.len()==0 ==> old(b).binds(id,h)),decreases depth,5int))]
    fn build<I: Interner>(
        &self,
        t: &TypeTable,
        m: &Recipes,
        id: Option<Child>,
        b: &mut Pool<I>,
        depth: u64,
    ) -> Result<TypeHandle, I::Error> {
        let links = if id.is_some() { Some(m) } else { None };
        let c = match self {
            Self::List(c) | Self::Promise(c) => {
                let edge = Edge::of(c, links);
                proof_decl! {assert(edge matches Edge::Allocation(k) ==> needs(*self,m,0,k));}
                let h = b.resolve(t, m, edge, depth)?;
                if matches!(self, Self::List(_)) {
                    Constructor::List(absence_payload(t, h))
                } else {
                    Constructor::Promise(h)
                }
            }
            Self::Cases(cases) => {
                let mut variants = Vec::with_capacity(cases.len());
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(b).stable(*b,t,m),variants@.len()==i,branches::<I>(t,cases@,variants@)))]
                for i in 0..cases.len() {
                    let (name, payload) = cases[i];
                    let ty = match payload {
                        Some(x) => Some(b.resolve(t, m, Edge::Type(x), depth)?),
                        None => None,
                    };
                    variants.push((name, ty));
                }
                Constructor::Cases(variants)
            }
            Self::Values(tags, row) => {
                let fields = Product::Joined(row, links);
                proof_decl! {
                    assert forall |i:int,k:Child| 0<=i<row.width() && #[trigger] follows(row.fields@[i].profile(),Some(m),k)
                       && id is Some implies available(b.local@,m,k) by {assert(needs(*self,m,i,k));}
                    assert(fields.supplied(b.local@,m));
                }
                if tags.is_empty() {
                    return fields.build(t, m, id, b, depth);
                }
                let mut variants = Vec::with_capacity(tags.len());
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(b).stable(*b,t,m),variants@.len()==i,tags_match(t,tags@,variants@,i as int)))]
                for i in 0..tags.len() {
                    variants.push(t.primitive(tags[i]));
                }
                if row.rows > 0 {
                    variants.push(fields.build(t, m, None, b, depth)?);
                }
                Constructor::Values(variants)
            }
        };
        b.raw.put(t, c)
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t,m),e matches Edge::Allocation(k) ==> available(old(self).local@,m,k),
        ensures out is Ok ==> old(self).stable(*final(self),t,m),out matches Ok(h) ==> I::assigned(t,e,h) && old(self).answer(e,t,h),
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
                let Some(Some(Checked::Projected(b))) = m.get(&id.address()) else {
                    return Err(I::invalid());
                };
                let h = match self.local.get(&id.address()) {
                    Some(Visit::Done(h)) | Some(Visit::Forward(h)) => *h,
                    Some(Visit::Active) if matches!(&**b, Body::List(_)) => t.dynamic(),
                    _ => return Err(I::invalid()),
                };
                proof_decl! {I::link(t,id,m,h);}
                return Ok(h);
            }
        };
        if depth == 0 {
            return Err(I::invalid());
        }
        let d = t.decide(terms, Need::Store);
        let present = self.base(t, m, &d.storage.present, depth - 1)?;
        let h = self.finish(t, present, t.wrapper(&d.storage))?;
        proof_decl! { assert(formed::<I>(t,d.storage.present,present)); I::bind(t,e,terms@,d,h); }
        if let Some(k) = key {
            self.known.insert(k, h);
        }
        Ok(h)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t,m),!(s matches Storage::Composite(_,Some(_))),
        ensures out is Ok ==> old(self).stable(*final(self),t,m),out matches Ok(h) ==> formed::<I>(t,*s,h),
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
            Storage::Composite(body, _) => body.build(t, m, None, self, depth)?,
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).sealed(t,m),attached(c.present,m),
        ensures out is Ok ==> final(self).sealed(t,m),out matches Ok(h) ==> installed::<I>(t,*c,h)))]
    pub(super) fn intern(
        &mut self,
        t: &TypeTable,
        m: &Recipes,
        c: &Carrier<Storage>,
    ) -> Result<TypeHandle, I::Error> {
        let h = match &c.present {
            Storage::Composite(_, Some(g)) => self.project(t, m, g.root)?,
            _ => self.base(t, m, &c.present, u32::MAX as u64 + 1)?,
        };
        proof_decl! { assert(formed::<I>(t,c.present,h)); }
        self.finish(t, h, t.wrapper(c))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).sealed(t,m),
        ensures out is Ok ==> final(self).sealed(t,m),
        out matches Ok(h) ==> completed::<I>(t,m,root,h)))]
    fn project(&mut self, t: &TypeTable, m: &Recipes, root: Child) -> Result<TypeHandle, I::Error> {
        if let Some(Visit::Done(h)) = self.local.get(&root.address()) {
            return Ok(*h);
        }
        let mut work = vec![(root, false)];
        proof_decl! {vstd::set_lib::lemma_len_subset(self.local@.dom(),m@.dom());}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.valid(t,m),self.pending(work@),ordered(self.local@,m,work@),
            self.local@.dom().len()<=m@.dom().len(),decreases m@.dom().len()-self.local@.dom().len(),work@.len()))]
        while !work.is_empty() {
            proof_decl! {let ghost start=self.local@.dom().len(); let ghost stack=work@;}
            let (id, finish) = work.pop().unwrap();
            proof_decl! { assert(stack =~= work@.push((id,finish))); }
            let k = id.address();
            let Some(Some(Checked::Projected(b))) = m.get(&k) else {
                return Err(I::invalid());
            };
            if finish {
                proof_decl! {assert(stack[stack.len()-1]==(id,true));}
                let h = b.build(t, m, Some(id), self, u32::MAX as u64 + 1)?;
                self.local.insert(k, Visit::Done(h));
            } else if let Some(status) = self.local.get(&k) {
                if matches!(status, Visit::Active) {
                    match &**b {
                        Body::List(_) => (),
                        Body::Values(tags, _) if tags.is_empty() => {
                            let h = self.raw.reserve(t, id)?;
                            self.local.insert(k, Visit::Forward(h));
                        }
                        _ => return Err(I::invalid()),
                    }
                }
            } else {
                self.local.insert(k, Visit::Active);
                work.push((id, true));
                enqueue(b, m, &mut work);
                proof_decl! {assert(work@[stack.len()-1]==(id,true));}
            }
            proof_decl! {
                assert(available(self.local@,m,id) || later(work@,stack.len()-2,id));
                assert forall |p:int,k:Child| 0<=p<stack.len()-1 && #[trigger] later(stack,p,k)
                    implies available(self.local@,m,k) || later(work@,p,k) by {
                    let j=choose |j:int| 0<=j && p<j<stack.len() && stack[j].0==k;
                    if j<stack.len()-1 {assert(work@[j].0==k);} else if work@.len()>=stack.len() {assert(work@[j].0==id);}
                }
                assert(ordered(self.local@,m,work@));
                assert(self.local@.dom().len()>start || (self.local@.dom().len()==start && work@.len()<stack.len()));
                assert(self.valid(t,m));
                vstd::set_lib::lemma_len_subset(self.local@.dom(),m@.dom());
            }
        }
        match self.local.get(&root.address()) {
            Some(Visit::Done(h)) => Ok(*h),
            _ => Err(I::invalid()),
        }
    }
}
