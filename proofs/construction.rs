use vstd::std_specs::hash::hash_map_inv;
use crate::types::NameId;
verus! {
pub(super) closed spec fn valid(g:Option<&Recipes>)->bool {
    g matches Some(p) ==> hash_map_inv(p)
}
spec fn follows(c:crate::records::Profile,g:Option<&Recipes>,k:Child)->bool {
    !c.1.contains(None) && c.1.contains(Some(k)) &&
        (g matches Some(p) && p@.contains_key(k.address()) &&
            (p@[k.address()] matches Some(Checked::Projected(_))))
}
spec fn edge(c:crate::records::Profile,g:Option<&Recipes>,e:Edge)->bool {
    &&& forall |k:Child| (e matches Edge::Allocation(i) && *i==k) <==>
        #[trigger] follows(c,g,k)
    &&& match e {
        Edge::Allocation(k)=>follows(c,g,*k),
        Edge::Alternatives(ts)=>ts@.to_set()==c.0,
        _=>false,
    }
}
impl Product<'_> {
    pub(super) closed spec fn width(self,t:&TypeTable)->nat {
        match self { Product::Declared(id)=> t.data.props(id).len(), Product::Joined(r,_)=>r.width() }
    }
}
/// Every i32 bit pattern denotes a value. A slot that also needs an
/// absence marker can hold every one of those integers exactly in f64.
pub(super) open spec fn readable(t:&TypeTable,x:TypeHandle)->TypeHandle {
    if x==t.registers.integer {t.registers.number} else {x}
}

pub(super) trait Dictionary: Sized {
    spec fn contains(t:&TypeTable,c:Constructor,h:TypeHandle)->bool;
    spec fn reserved(t:&TypeTable,id:Child,h:TypeHandle)->bool;
    spec fn assigned(t:&TypeTable,e:Edge,h:TypeHandle)->bool;
}
impl Product<'_> {
    spec fn emitted<I:Dictionary>(self,t:&TypeTable,i:int,f:(String,TypeHandle))->bool {
        let placed=|name:NameId,optional:bool,x:TypeHandle| t.spelling(name)==vstd::utf8::encode_utf8(f.0@)
            && if optional { I::contains(t,Constructor::Optional(readable(t,x),crate::Absence::Undefined),f.1) } else {x==f.1};
        match self {
            Product::Declared(k)=>{let p=t.data.props(k)[i]; exists |x| #[trigger] I::assigned(t,Edge::Type(p.ty),x) && placed(p.name,p.optional,x)},
            Product::Joined(r,g)=>{let c=r.fields@[i]; exists |e,x| edge(c.profile(),g,e) && #[trigger] I::assigned(t,e,x) && placed(c.key(),r.missing(i),x)},
        }
    }
    spec fn prefix<I:Dictionary>(self,t:&TypeTable,f:Seq<(String,TypeHandle)>)->bool {
        forall |i:int| 0<=i<f.len() ==> self.emitted::<I>(t,i,#[trigger] f[i])
    }
    spec fn built<I:Dictionary>(self,t:&TypeTable,id:Option<Child>,h:TypeHandle)->bool {
        exists |fs:Vec<(String,TypeHandle)>,forward| #[trigger] I::contains(t,Constructor::Object(fs,id,forward),h) && (forward is Some ==> forward==Some(h)) &&
            fs@.len()==self.width(t) && self.prefix::<I>(t,fs@)
    }
}
pub(super) closed spec fn tuple<I:Dictionary>(t:&TypeTable,ts:Seq<Ty>,fs:Seq<TypeHandle>)->bool {
    forall |i:int| 0<=i<fs.len() ==> I::assigned(t,Edge::Type(ts[i]),#[trigger] fs[i])
}
impl Signature {
    pub(super) open spec fn declared<I:Dictionary>(self,t:&TypeTable,p:Seq<Ty>,result:Ty)->bool {
        self.params@.len()==p.len() && tuple::<I>(t,p,self.params@) && I::assigned(t,Edge::Type(result),self.result)
    }
}
spec fn branches<I:Dictionary>(t:&TypeTable,ts:Seq<(Label,Option<Ty>)>,fs:Seq<(Label,Option<TypeHandle>)>)->bool {
    forall |i:int| 0<=i<fs.len() ==> {let f=#[trigger] fs[i]; f.0==ts[i].0 &&
        match ts[i].1 { Some(x)=>f.1 matches Some(h) && I::assigned(t,Edge::Type(x),h),None=>f.1 is None }}
}
spec fn tags_match(t:&TypeTable,ts:Seq<crate::Primitive>,fs:Seq<TypeHandle>,n:int)->bool {
    forall |i:int| 0<=i<n ==> #[trigger] fs[i]==t.scalar(ts[i])
}
spec fn built<I:Dictionary>(t:&TypeTable,b:Body,g:Option<&Recipes>,id:Option<Child>,h:TypeHandle)->bool {
    match b {
        Body::Promise(c)|Body::List(c)=>exists |x,e| edge(c@,g,e) && #[trigger] I::assigned(t,e,x) &&
            I::contains(t,if b is Promise {Constructor::Promise(x)} else {Constructor::List(readable(t,x))},h),
        Body::Cases(cs)=>exists |fs:Vec<(Label,Option<TypeHandle>)>| #[trigger] I::contains(t,Constructor::Cases(fs),h) &&
            fs@.len()==cs@.len() && branches::<I>(t,cs@,fs@),
        Body::Values(ts,r)=>{
            let row=Product::Joined(&r,g);
            if ts@.len()==0 {row.built::<I>(t,id,h)} else {
                exists |v:Vec<TypeHandle>| #[trigger] I::contains(t,Constructor::Values(v),h) &&
                    v@.len()==ts@.len()+(if r.rows>0 {1nat} else {0nat}) && tags_match(t,ts@,v@,ts@.len() as int) &&
                    (r.rows>0 ==> row.built::<I>(t,None,v@.last()))
            }
        },
    }
}
pub(super) closed spec fn formed<I:Dictionary>(t:&TypeTable,s:Storage,h:TypeHandle)->bool {
    match s {
        Storage::Typed(x)=>x==h,
        Storage::Fixed(Aggregate::Record(p))=>Product::Declared(p).built::<I>(t,None,h),
        Storage::Fixed(Aggregate::Array(y))=>exists |x| #[trigger] I::contains(t,Constructor::List(readable(t,x)),h) && I::assigned(t,Edge::Type(y),x),
        Storage::Promise(y,_)=>exists |x| #[trigger] I::contains(t,Constructor::Promise(x),h) && I::assigned(t,Edge::Type(y),x),
        Storage::Fixed(Aggregate::Tuple(k))=>exists |fs:Vec<TypeHandle>| #[trigger] I::contains(t,Constructor::Tuple(fs),h) &&
            fs@.len()==t.members(k).len() && tuple::<I>(t,t.members(k),fs@),
        Storage::Composite(b,None)=>built::<I>(t,*b,None,None,h),
        Storage::Composite(_,Some(g))=>attached(s,&*g.recipes) && completed::<I>(t,&*g.recipes,g.root,h),
    }
}
pub(super) open spec fn installed<I:Dictionary>(t:&TypeTable,s:Carrier<Storage>,h:TypeHandle)->bool {
    if s.present==Storage::Typed(t.registers.dynamic) {
        h==t.registers.dynamic && formed::<I>(t,s.present,h)
    } else {
        match s.absent {
            Some(a)=>exists |x| #[trigger] I::contains(t,Constructor::Optional(readable(t,x),a),h) &&
                formed::<I>(t,s.present,x),
            None=>formed::<I>(t,s.present,h),
        }
    }
}
pub(super) open spec fn attached(s:Storage,m:&Recipes)->bool {
    s matches Storage::Composite(b,Some(g)) ==> *g.recipes==*m && m@.contains_key(g.root.address()) &&
        (m@[g.root.address()] matches Some(Checked::Projected(r)) && *b==*r)
}
pub(super) closed spec fn completed<I:Dictionary>(t:&TypeTable,m:&Recipes,id:Child,h:TypeHandle)->bool{
    &&& m@.contains_key(id.address())
    &&& m@[id.address()] matches Some(Checked::Projected(b)) && built::<I>(t,*b,Some(m),Some(id),h)
}
pub(super) trait Semantics: Dictionary {
    proof fn bind(t:&TypeTable,e:Edge,ts:Seq<Ty>,d:crate::types::Decision,h:TypeHandle)
        requires (match e { Edge::Type(x)=>ts==t.atoms(x), Edge::Alternatives(xs)=>ts==xs@, _=>false }),
            t.decided(ts,Need::Store,d),installed::<Self>(t,d.storage,h),
        ensures Self::assigned(t,e,h);
    proof fn link(t:&TypeTable,id:Child,m:&Recipes,h:TypeHandle)
        requires completed::<Self>(t,m,id,h) || Self::reserved(t,id,h) ||
            (m@[id.address()] matches Some(Checked::Projected(b)) && *b is List && h==t.registers.dynamic),
        ensures Self::assigned(t,Edge::Allocation(&id),h);
}
broadcast use {Seq::<_>::lemma_push_map_commute,vstd::seq_lib::lemma_seq_contains_after_push};
spec fn projected(m:&Recipes,k:Child)->bool {m@.contains_key(k.address()) && (m@[k.address()] matches Some(Checked::Projected(_)))}
impl Record {
    spec fn scanned(self,v:Set<Address>,m:&Recipes,n:Option<usize>)->bool {
        forall |i:int,k:Child| 0<=i<self.width() && (n is None || i+n.unwrap()>=self.width()) &&
            #[trigger] follows(self.fields@[i].profile(),Some(m),k) ==> v.contains(k.address())
    }
}
impl Body {
    spec fn scanned(self,v:Set<Address>,m:&Recipes,n:Option<usize>)->bool {
        match self {
            Body::List(c)=>n!=Some(0usize) ==> (forall |k:Child| #[trigger] follows(c@,Some(m),k) ==> v.contains(k.address())),
            Body::Promise(c)=>n!=Some(0usize) ==> (forall |k:Child| #[trigger] follows(c@,Some(m),k) ==> v.contains(k.address())),
            Body::Values(_,r)=>r.scanned(v,m,n),
            _=>true,
        }
    }
}
impl<I:Interner> Pool<I>{
    spec fn pending(self,w:Seq<(&Child,usize)>)->bool {
        forall |id:Child| #[trigger] self.local@.contains_key(id.address()) && self.local@[id.address()] !is Done
            ==> w.map_values(|p:(&Child,usize)|*p.0).contains(id)
    }
    pub(super) closed spec fn sealed(self,t:&TypeTable,m:&Recipes)->bool {
        self.valid(t,m) && self.pending(seq![])
    }
    spec fn binds(self,id:Option<Child>,x:TypeHandle)->bool {
        id matches Some(k) ==> (self.local@.contains_key(k.address()) ==> (self.local@[k.address()] matches Visit::Forward(y) ==> y==x))
    }
    spec fn answer(self,e:Edge,t:&TypeTable,h:TypeHandle)->bool {
        e matches Edge::Allocation(k) ==> self.local@.contains_key(k.address()) &&
            match self.local@[k.address()]{
                Visit::Active=>h==t.registers.dynamic,
                Visit::Forward(x)|Visit::Done(x)=>x==h,
            }
    }
    pub(super) closed spec fn stable(self,z:Self,t:&TypeTable,m:&Recipes)->bool {
        &&& z.valid(t,m) && self.local@.dom() =~= z.local@.dom()
        &&& forall |k| #[trigger] self.local@.contains_key(k) ==> self.local@[k]==z.local@[k]
            || (self.local@[k] is Active && z.local@[k] is Forward)
    }
    pub(super) closed spec fn valid(self,t:&TypeTable,m:&Recipes)->bool{
        &&& hash_map_inv(m) && hash_map_inv(&self.known) && hash_map_inv(&self.local)
        &&& forall |s:Storage,k| #[trigger] s.address()==Some(k) && #[trigger] self.known@.contains_key(k)
            ==> formed::<I>(t,s,self.known@[k])
        &&& forall |id:u32| #[trigger] self.known@.contains_key((0u8,id))
            ==> I::assigned(t,Edge::Type(Ty(id)),self.known@[(0u8,id)])
        &&& self.local@.dom().subset_of(m@.dom())
        &&& forall |id:Child| #[trigger] self.local@.contains_key(id.address()) ==> match self.local@[id.address()] {
            Visit::Done(h)=>completed::<I>(t,m,id,h),
            Visit::Forward(h)=>I::reserved(t,id,h) && (m@[id.address()] matches Some(Checked::Projected(b)) && *b matches Body::Values(ts,_) && ts@.len()==0),
            _=>true,
        }
    }
}
}