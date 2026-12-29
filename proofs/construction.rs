use vstd::std_specs::hash::hash_map_inv;
verus! {
pub(super) closed spec fn valid(g:Option<&Projection>)->bool {
    g matches Some(p) ==> hash_map_inv(&*p.recipes)
}
pub(super) open spec fn ready(s:Storage)->bool {
    s matches Storage::Composite(_,Some(g)) ==> hash_map_inv(&*g.recipes)
}
spec fn edge(c:crate::records::Profile,g:Option<&Projection>,e:Edge)->bool {
    &&& forall |k:Child| (e matches Edge::Allocation(_,i,_) && i==k) <==>
        (!c.1.contains(None) && #[trigger] c.1.contains(Some(k)) &&
        (g matches Some(p) && p.recipes@.contains_key(k.address()) &&
            (p.recipes@[k.address()] matches Some(Checked::Projected(_)))))
    &&& match e {
        Edge::Allocation(p,k,b)=>g==Some(p) && (p.recipes@[k.address()] matches Some(Checked::Projected(r)) && *r==*b),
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
pub(super) closed spec fn represents(b:Body,g:Option<&Projection>,a:Shape)->bool {
    match b {
        Body::Functions{environment,..}=>a==Shape::Callable(environment),
        Body::Cases(c)=> a matches Shape::Cases(s) && s@==c@,
        Body::List(c)=> a matches Shape::List(e,q) && q==g && edge(c@,g,e),
        Body::Values(v,r)=> if v@.len()==0 {a==Shape::Object(Product::Joined(&r,g))} else {
            a matches Shape::Values(ts,p) && ts@==v@ && p.is_some()==(r.rows>0) && (p is Some ==> p.unwrap()==Product::Joined(&r,g))
        }
    }
}
pub(super) closed spec fn describes(s:Carrier<Storage>,f:Carrier<Shape>)->bool {
    let a=f.present;
    s.absent==f.absent && match s.present {
        Storage::Typed(h)=> a==Shape::Known(h),
        Storage::Fixed(Aggregate::Tuple(i))=>a==Shape::Tuple(i),
        Storage::Fixed(Aggregate::Array(t))=>a==Shape::List(Edge::Type(t),None),
        Storage::Fixed(Aggregate::Record(id))=>a==Shape::Object(Product::Declared(id)),
        Storage::Promise(value,_)=>a==Shape::Promise(value),
        Storage::Composite(b,g)=> represents(*b,match g { Some(p)=>Some(&p),None=>None },a),
    }
}

impl Shape<'_> {
    pub(super) open spec fn usable(self)->bool {valid(self.projection()) && (self matches Shape::Values(_,Some(p)) ==> p.ready())}
    pub(super) closed spec fn follows(self,t:&TypeTable,i:int,o:Option<Edge>)->bool {
        match self {
            Shape::List(e,_)=>o==if i==0 {Some(e)} else {None},
            Shape::Object(p)=>o.is_some()==(0<=i<p.width(t)) &&
                (o matches Some(e) ==> exists |n,b| #[trigger] p.field_at(t,i,(n,e,b))),
            _=>o is None
        }
    }
}
pub(super) trait Dictionary: Sized {
    spec fn contains(t:&TypeTable,c:Constructor,h:TypeHandle)->bool;
    spec fn assigned(t:&TypeTable,e:Edge,h:TypeHandle)->bool;
}
impl Product<'_> {
    spec fn emitted<I:Dictionary>(self,t:&TypeTable,i:int,f:(String,TypeHandle))->bool {
            exists |p:(NameId,Edge,bool),x| #[trigger] self.field_at(t,i,p) && #[trigger] I::assigned(t,p.1,x) && t.spelling(p.0)==vstd::utf8::encode_utf8(f.0@) &&
                (if p.2 {I::contains(t,Constructor::Optional(x,crate::Absence::Undefined),f.1)} else {x==f.1})
    }
    spec fn prefix<I:Dictionary>(self,t:&TypeTable,fs:Seq<(String,TypeHandle)>)->bool {
        forall |i:int| 0<=i<fs.len() ==> self.emitted::<I>(t,i,#[trigger] fs[i])
    }
    spec fn built<I:Dictionary>(self,t:&TypeTable,id:Option<Child>,h:TypeHandle)->bool {
        exists |fs:Vec<(String,TypeHandle)>| #[trigger] I::contains(t,Constructor::Object(fs,id),h) &&
            fs@.len()==self.width(t) && self.prefix::<I>(t,fs@)
    }
}
spec fn tuple<I:Dictionary>(t:&TypeTable,ts:Seq<Ty>,fs:Seq<TypeHandle>)->bool {
    forall |i:int| 0<=i<fs.len() ==> I::assigned(t,Edge::Type(ts[i]),#[trigger] fs[i])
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
        Shape::List(e,_)=>exists |x| #[trigger] I::contains(t,Constructor::List(x),h) && I::assigned(t,e,x),
        Shape::Promise(y)=>exists |x| #[trigger] I::contains(t,Constructor::Promise(x),h) && I::assigned(t,Edge::Type(y),x),
        Shape::Tuple(k)=>exists |fs:Vec<TypeHandle>| #[trigger] I::contains(t,Constructor::Tuple(fs),h) &&
            fs@.len()==t.members(k).len() && tuple::<I>(t,t.members(k),fs@),
        Shape::Cases(cs)=>exists |fs:Vec<(Label,Option<TypeHandle>)>| #[trigger] I::contains(t,Constructor::Cases(fs),h) &&
            fs@.len()==cs@.len() && branches::<I>(t,cs@,fs@),
        Shape::Values(ts,r)=>exists |v:Vec<TypeHandle>| #[trigger] I::contains(t,Constructor::Values(v),h) &&
            v@.len()==ts@.len()+(if r is Some {1nat} else {0nat}) && tags_match(t,ts@,v@,ts@.len() as int) &&
            (r matches Some(row) ==> row.built::<I>(t,None,v@.last())),
        Shape::Callable(e)=>I::contains(t,Constructor::Callable(e),h),
    }
}
pub(super) open spec fn defined<I:Dictionary>(t:&TypeTable,s:Shape,h:TypeHandle)->bool {
    built::<I>(t,s,match s.projection(){Some(g)=>Some(g.root),None=>None},h)
}
pub(super) open spec fn registered<I:Dictionary>(t:&TypeTable,s:Carrier<Shape>,h:TypeHandle)->bool {
    match s.absent {
        Some(a)=>exists |x| #[trigger] I::contains(t,Constructor::Optional(x,a),h) && defined::<I>(t,s.present,x),
        None=>defined::<I>(t,s.present,h),
    }
}
pub(super) open spec fn installed<I:Dictionary>(t:&TypeTable,s:Carrier<Storage>,h:TypeHandle)->bool {
    exists |a| #[trigger] describes(s,a) && a.present.usable() && #[trigger] registered::<I>(t,a,h)
}
}