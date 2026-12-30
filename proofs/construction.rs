use vstd::std_specs::hash::hash_map_inv;
verus! {
pub(super) closed spec fn valid(g:Option<&Recipes>)->bool {
    g matches Some(p) ==> hash_map_inv(p)
}
pub(super) open spec fn ready(s:Storage)->bool {
    s matches Storage::Composite(_,Some(g)) ==> hash_map_inv(&*g.recipes)
}
spec fn follows(c:crate::records::Profile,g:Option<&Recipes>,k:Child)->bool {
    !c.1.contains(None) && c.1.contains(Some(k)) &&
        (g matches Some(p) && p@.contains_key(k.address()) &&
            (p@[k.address()] matches Some(Checked::Projected(_))))
}
spec fn edge(c:crate::records::Profile,g:Option<&Recipes>,e:Edge)->bool {
    &&& forall |k:Child| (e matches Edge::Allocation(i) && i==k) <==>
        #[trigger] follows(c,g,k)
    &&& match e {
        Edge::Allocation(k)=>follows(c,g,k),
        Edge::Alternatives(ts)=>ts@.to_set()==c.0,
        _=>false,
    }
}
impl Product<'_> {
    pub(super) closed spec fn ready(self)->bool { self matches Product::Joined(_,g) ==> valid(g) }
    pub(super) closed spec fn width(self,t:&TypeTable)->nat {
        match self { Product::Declared(id)=> t.data.props(id).len(), Product::Joined(r,_)=>r.width() }
    }
    pub(super) closed spec fn field_at(self,t:&TypeTable,i:int,v:(NameId,Edge,bool))->bool {
        match self {
            Product::Declared(id)=>{let p=t.data.props(id)[i]; v==(p.name,Edge::Type(p.ty),p.optional)},
            Product::Joined(r,g)=>{let c=r.fields@[i]; v.0==c.key() && edge(c.profile(),g,v.1) && v.2==r.missing(i)},
        }
    }
}
pub(super) closed spec fn represents(b:Body,g:Option<&Recipes>,a:Shape)->bool {
    match b {
        Body::Cases(c)=> a matches Shape::Cases(s) && s@==c@,
        Body::Promise(c)=>a matches Shape::Promise(e) && edge(c@,g,e),
        Body::List(c)=> a matches Shape::List(e) && edge(c@,g,e),
        Body::Values(v,r)=> if v@.len()==0 {a==Shape::Object(Product::Joined(&r,g))} else {
            a matches Shape::Values(ts,p) && ts@==v@ && p.is_some()==(r.rows>0) && (p is Some ==> p.unwrap()==Product::Joined(&r,g))
        }
    }
}
pub(super) closed spec fn describes(s:Storage,a:Shape)->bool {
    match s {
        Storage::Typed(h)=> a==Shape::Known(h),
        Storage::Fixed(Aggregate::Tuple(i))=>a==Shape::Tuple(i),
        Storage::Fixed(Aggregate::Array(t))=>a==Shape::List(Edge::Type(t)),
        Storage::Fixed(Aggregate::Record(id))=>a==Shape::Object(Product::Declared(id)),
        Storage::Promise(value,_)=>a==Shape::Promise(Edge::Type(value)),
        Storage::Composite(b,g)=> represents(*b,match g { Some(p)=>Some(&*p.recipes),None=>None },a),
    }
}

impl Shape<'_> {
    pub(super) open spec fn usable(self)->bool {(self matches Shape::Object(p) ==> p.ready()) && (self matches Shape::Values(_,Some(p)) ==> p.ready())}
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
            exists |p:(NameId,Edge,bool),x| #[trigger] self.field_at(t,i,p) && #[trigger] I::assigned(t,p.1,x) && t.spelling(p.0)==vstd::utf8::encode_utf8(f.0@) &&
                (if p.2 {I::contains(t,Constructor::Optional(readable(t,x),crate::Absence::Undefined),f.1)} else {x==f.1})
    }
    spec fn prefix<I:Dictionary>(self,t:&TypeTable,fs:Seq<(String,TypeHandle)>)->bool {
        forall |i:int| 0<=i<fs.len() ==> self.emitted::<I>(t,i,#[trigger] fs[i])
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
spec fn tags_match(t:&TypeTable,ts:Seq<Primitive>,fs:Seq<TypeHandle>,n:int)->bool {
    forall |i:int| 0<=i<n ==> #[trigger] fs[i]==t.scalar(ts[i])
}
pub(super) closed spec fn built<I:Dictionary>(t:&TypeTable,s:Shape,id:Option<Child>,h:TypeHandle)->bool {
    match s {
        Shape::Known(x)=>x==h,
        Shape::Object(p)=>p.built::<I>(t,id,h),
        Shape::List(e)=>exists |x| #[trigger] I::contains(t,Constructor::List(readable(t,x)),h) && I::assigned(t,e,x),
        Shape::Promise(y)=>exists |x| #[trigger] I::contains(t,Constructor::Promise(x),h) && I::assigned(t,y,x),
        Shape::Tuple(k)=>exists |fs:Vec<TypeHandle>| #[trigger] I::contains(t,Constructor::Tuple(fs),h) &&
            fs@.len()==t.members(k).len() && tuple::<I>(t,t.members(k),fs@),
        Shape::Cases(cs)=>exists |fs:Vec<(Label,Option<TypeHandle>)>| #[trigger] I::contains(t,Constructor::Cases(fs),h) &&
            fs@.len()==cs@.len() && branches::<I>(t,cs@,fs@),
        Shape::Values(ts,r)=>exists |v:Vec<TypeHandle>| #[trigger] I::contains(t,Constructor::Values(v),h) &&
            v@.len()==ts@.len()+(if r is Some {1nat} else {0nat}) && tags_match(t,ts@,v@,ts@.len() as int) &&
            (r matches Some(row) ==> row.built::<I>(t,None,v@.last())),
    }
}
pub(super) closed spec fn formed<I:Dictionary>(t:&TypeTable,s:Storage,h:TypeHandle)->bool {
    match s {
        Storage::Composite(_,Some(g))=>attached(s,&*g.recipes) && completed::<I>(t,&*g.recipes,g.root,h),
        _=>exists |a| #[trigger] describes(s,a) && a.usable() && #[trigger] built::<I>(t,a,None,h),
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
    &&& m@[id.address()] matches Some(Checked::Projected(b)) && (exists |s:Shape| #[trigger] represents(*b,Some(m),s) && s.usable() && built::<I>(t,s,Some(id),h))
}
pub(super) trait Semantics: Dictionary {
    proof fn bind(t:&TypeTable,e:Edge,ts:Seq<Ty>,d:crate::types::Decision,h:TypeHandle)
        requires (match e { Edge::Type(x)=>ts==t.atoms(x), Edge::Alternatives(xs)=>ts==xs@, _=>false }),
            t.decided(ts,Need::Store,d),installed::<Self>(t,d.storage,h),
        ensures Self::assigned(t,e,h);
    proof fn link(t:&TypeTable,id:Child,m:&Recipes,h:TypeHandle)
        requires completed::<Self>(t,m,id,h) || Self::reserved(t,id,h) ||
            (m@[id.address()] matches Some(Checked::Projected(b)) && *b is List && h==t.registers.dynamic),
        ensures Self::assigned(t,Edge::Allocation(id),h);
}
use crate::law::later;
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,crate::law::later_push, Seq::<_>::lemma_prefix_index_eq};
type Stack=Seq<(Child,bool)>;
spec fn needs(b:Body,m:&Recipes,i:int,k:Child)->bool {
    match b {
        Body::Promise(c)|Body::List(c)=>i==0 && follows(c@,Some(m),k),
        Body::Values(_,r)=>0<=i<r.width() && follows(r.fields@[i].profile(),Some(m),k),
        _=>false,
    }
}
spec fn extension(w:Stack,y:Stack)->bool {
    &&& w.is_prefix_of(y)
    &&& forall |x| w.contains(x) ==> #[trigger] y.contains(x)
    &&& forall |p:int| w.len()<=p<y.len() ==> !(#[trigger] y[p]).1
}
spec fn sent(b:Body,m:&Recipes,w:Stack,p:int,n:int)->bool {
    forall |i:int,k:Child| (n<0 || i<n) && #[trigger] needs(b,m,i,k) ==> later(w,p,k)
}
spec fn available(v:Map<Address,Visit>,m:&Recipes,k:Child)->bool {
    let a=k.address();
    v.contains_key(a) && (m@[a] matches Some(Checked::Projected(_))) && (v[a] !is Active || (m@[a] matches Some(Checked::Projected(b)) && *b is List))
}
impl Product<'_> {
    spec fn supplied(self,v:Map<Address,Visit>,m:&Recipes)->bool {
        self matches Product::Joined(r,Some(g)) ==> (forall |i:int,k:Child| 0<=i<r.width() &&
            #[trigger] follows(r.fields@[i].profile(),Some(g),k) ==> available(v,m,k))
    }
}
impl Shape<'_> {
    spec fn supplied(self,v:Map<Address,Visit>,m:&Recipes)->bool {
        match self {
            Shape::Object(p) | Shape::Values(_,Some(p))=>p.supplied(v,m),
            Shape::Promise(Edge::Allocation(k))|Shape::List(Edge::Allocation(k))=>available(v,m,k),
            _=>true,
        }
    }
}
spec fn ordered(v:Map<Address,Visit>,m:&Recipes,w:Stack)->bool {
    forall |p:int| 0<=p<w.len() && (#[trigger] w[p]).1 ==>
        (m@[w[p].0.address()] matches Some(Checked::Projected(b)) ==> forall |i:int,k:Child| #[trigger] needs(*b,m,i,k) ==> available(v,m,k) || later(w,p,k))

}
impl<I:Interner> Pool<I>{
    spec fn pending(self,w:Seq<(Child,bool)>)->bool {
        forall |id:Child| #[trigger] self.local@.contains_key(id.address()) && self.local@[id.address()] !is Done
            ==> w.contains((id,true))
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
    pub(super) closed spec fn stable(self,z:Self,t:&TypeTable,m:&Recipes)->bool {z.local==self.local && z.valid(t,m)}
    pub(super) closed spec fn valid(self,t:&TypeTable,m:&Recipes)->bool{
        &&& hash_map_inv(m) && hash_map_inv(&self.known) && hash_map_inv(&self.local)
        &&& forall |s:Shape,k| #[trigger] s.address()==Some(k) && #[trigger] self.known@.contains_key(k)
            ==> built::<I>(t,s,None,self.known@[k])
        &&& forall |id:u32| #[trigger] self.known@.contains_key((0u8,id))
            ==> I::assigned(t,Edge::Type(Ty(id)),self.known@[(0u8,id)])
        &&& self.local@.dom().subset_of(m@.dom())
        &&& forall |id:Child| #[trigger] self.local@.contains_key(id.address()) ==> match self.local@[id.address()] {
            Visit::Done(h)=>completed::<I>(t,m,id,h),
            Visit::Forward(h)=>I::reserved(t,id,h),
            _=>true,
        }
    }
}
}