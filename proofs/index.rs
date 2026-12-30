use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::ordered;
use crate::fact::{fires,interaction,image,transition,Facts,facts};
broadcast use {Seq::<_>::to_set_ensures,crate::unions::flattening,vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push,Seq::<_>::lemma_take_len};
pub(super) open spec fn unary(a:Fact)->nat { if a is Declare {1} else {0} }
pub(super) open spec fn matching(t:&TypeTable,emit:bool)->crate::law::Match<Fact> {
    |a:Fact,b:Fact| if emit {fires(t,a,b)} else {a.candidate(t,b)}
}
#[verifier::opaque]
pub(super) closed spec fn once(p:Row,t:&TypeTable,start:int)->bool {
    forall |i:int,j:int,k:int,emit:bool| #![trigger crate::law::owner(p,start,k,matching(t,emit),p[j],p[i])] 0<=i<=j<p.len() ==> {
        crate::law::owner(p,start,k,matching(t,emit),p[j],p[i]) == (k==j && matching(t,emit)(p[i],p[j]) && j>=start)
    }
}
pub(super) proof fn owned(z:Index,t:&TypeTable,start:int)
    requires z.valid(t),0<=start<=z@.len()
    ensures once(z@,t,start)
{
    let p=z@;
    reveal(once); reveal(Fact::candidate);
    assert forall |i:int,j:int,k:int,emit:bool| #![trigger crate::law::owner(p,start,k,matching(t,emit),p[j],p[i])] 0<=i<=j<p.len() implies {
        let m=matching(t,emit);
        (crate::law::owner(p,start,k,m,p[j],p[i])) == (k==j && m(p[i],p[j]) && j>=start)
    } by {
        crate::law::arrival(p,start,k,matching(t,emit),i,j);
        assert forall |f:Fact| #![trigger interaction(t,p[i],p[j],f)] #![trigger interaction(t,p[j],p[i],f)] interaction(t,p[i],p[j],f)==interaction(t,p[j],p[i],f) by {}
    }
}
pub(super) open spec fn partners(p:Row,a:Fact,t:&TypeTable)->Row {
    crate::law::row(p,a,matching(t,false))
}
pub(super) open spec fn deliveries(p:Row,a:Fact,t:&TypeTable)->nat {
    crate::law::row(p,a,matching(t,true)).len()+unary(a)
}
type Row=Seq<Fact>;
type List=Seq<usize>;
type Posts=Map<Bucket,Offsets>;
impl View for Index {
    type V=Row;
    closed spec fn view(&self)->Row { self.entries@.items }
}
spec fn offsets(m:Posts,k:Bucket) -> List {
    if m.contains_key(k) {m[k]@} else { Seq::empty() }
}
impl Fact {
    spec fn key(self,t:&TypeTable)->SelectorKey {
        use Property::*;
        match self {
            Self::Site(a)=>match a.property {
                Selector::Capture(k)=>(Topic::Capture,k.0),
                Selector::Member(_,k) | Selector::Has(k) | Selector::Absent(k)=>match k {
                    Field(n)=>match crate::array_position(t.spelling(n)) {Some(i)=>(Topic::Item,i),None=>(Topic::Text,n.0)},
                    Item(i)=>(Topic::Item,i),
                    Symbol(n)=>(Topic::Symbol,n.0),
                    _=>(Topic::Computed,0),
                },
                _=>(Topic::Computed,0),
            },
            _=>ALL,
        }
    }
    spec fn posts(self,t:&TypeTable,k:Bucket)->bool {
        let (n,d)=self.lane();
        k==n.channel(d,ALL) || k==n.channel(d,self.key(t))
    }
    #[verifier::opaque]
    pub(super) closed spec fn candidate(self,t:&TypeTable,b:Self)->bool {
        match (self,b) {
            (Fact::Publish(i,_),Fact::Consume(j,_)) | (Fact::Consume(j,_),Fact::Publish(i,_))=>i==j,
            (Fact::Site(a),Fact::Site(z))=>a.object==z.object && (a.port is Read)!=(z.port is Read) &&
                (self.key(t).0 is Computed || b.key(t).0 is Computed || self.key(t)==b.key(t)),
            _=>false,
        }
    }
}
spec fn sorted(p:Row,x:List) -> bool {
    &&& forall |i:int| 0<=i<x.len() ==> #[trigger] x[i]<p.len()
    &&& forall |i:int,j:int| 0<=i<j<x.len() ==> #[trigger] x[i] < #[trigger] x[j]
}
spec fn index(t:&TypeTable,p:Row,k:Bucket,x:List) -> bool {
    &&& sorted(p,x)
    &&& x.map_values(|i:usize|p[i as int]) =~= p.filter(|a:Fact|a.posts(t,k))
    &&& forall |i:usize| i < p.len() ==> (#[trigger] x.contains(i) <==> p[i as int].posts(t,k))
}
#[verifier::opaque]
spec fn indexed(p:Row,m:Posts,t:&TypeTable)->bool {
    p.len()<=usize::MAX && forall |k:Bucket| index(t,p,k,#[trigger] offsets(m,k))
}
spec fn selected(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List) -> bool {
    &&& p.len()<=usize::MAX && sorted(p,x) && sorted(p,y)
    &&& forall |r:usize| #![trigger x.contains(r)] #![trigger y.contains(r)] r<p.len() ==> {
        &&& !(x.contains(r) && y.contains(r))
        &&& (accept(p[r as int]) <==> x.contains(r) || y.contains(r))
    }
}
pub(super) open spec fn arm(f:Fact)->Ty {
    match f { Fact::Publish(_,Datum::Value(v))=>v.ty, _=>Ty::NEVER }
}
impl Evidence {
    pub(super) open spec fn callable(self,t:&TypeTable,c:crate::body::Callee)->Option<crate::TemplateId> {
        use crate::{FuncIdentity::*,body::Callee};
        if let Evidence::One(v)=self {
            let k=t.form(v.ty);
            match c {
                Callee::Direct(id)=>Some(id),
                Callee::Callback=>match k {
                    TyKind::Func(Capturing(f)|Fresh(f)|Static(f))=>Some(f),
                    _=>None,
                },
                Callee::Member{receiver,builtin,property} => {
                    let applicable = match receiver {
                        crate::body::Receiver::Array => k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_)),
                        crate::body::Receiver::Native(ty) => v.ty == ty,
                    };
                    Some(if applicable {builtin} else {property})
                },
            }
        } else {None}
    }
}
pub(super) open spec fn evidence(v:Row)->Evidence {
        if v.len()==0 {Evidence::Pending} else if v.len()==1 {
            match v[0] {Fact::Publish(_,Datum::Value(x))=>Evidence::One(x),_=>Evidence::Mixed}
        } else {Evidence::Mixed}
    }
/// A slot can only keep native references to objects whose entire write graph is consistent.
type Policy=Keep<Node>;
/// Publication and mutation create the two directions of the same ownership graph.
pub(super) closed spec fn dependency(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(_,Datum::Value(v))=>match crate::member::identity(v) {Some(o)=>Some(Node::Object(o)),None=>None},
        Fact::Site(w) if w.port is Write=>Some(Node::Slot(w.at())),
        _=>None,
    }
}
spec fn visible(n:Node,returns:bool)->bool {
    use crate::relation::Place;
    match n {
        Node::Object(o)=>o is Exposed || (o matches Object::Local(a) && a.0.1==u32::MAX),
        Node::Slot(i)=>{
            let env=InstanceId(i.0.0).env();
            (i.0.0<u32::MAX && i==Slot::module_storage(i.0.0)) || returns && i==env(Place::Result) || i==env(Place::Exception(None)) || i==env(Place::Outside)
        },
    }
}
/// A caller-owned object can retain the stored value after the writer exits.
spec fn crosses(f:Fact)->bool {
    f matches Fact::Site(w) && w.port is Write && (w.object matches Object::Local(a) && a.0.0!=w.at().0.0)
}
spec fn active(p:Row,x:Node)->bool {
    history(p,x).len()>0
}
spec fn conflict(p:Row,t:&TypeTable,f:Fact)->bool {
    f matches Fact::Publish(_,Datum::Value(v)) && (crate::member::identity(v) matches Some(o) &&
        (t.form(v.ty) matches TyKind::Fixed(s) && !permits(p,o,t,s)))
}
use crate::law::{Rule,Keep,stable,survives,obstruction};
spec fn reason(p:Row,t:&TypeTable,i:int,q:Query,x:Node,y:Option<Node>)->bool {
    let a=p[i];
    let u=owner(a);
    let v=dependency(a);
    match q {
        Query::Escape(ret)=> (u==Some(x) && y is None && visible(x,ret)) ||
            (v==Some(x) && (u==y || y is None && crosses(a))),
        Query::Layout=> v is Some && (u==Some(x) && v==y ||
            v==Some(x) && y is None && conflict(p,t,a)),
    }
}
pub(super) closed spec fn reasons(p:Row,t:&TypeTable,q:Query)->Rule<Node> {
    |x:Node,y:Option<Node>| exists |i:int| 0<=i<p.len() && #[trigger] reason(p,t,i,q,x,y)
}
spec fn feasible(p:Row,t:&TypeTable,q:Query,x:Node)->bool {
    survives(reasons(p,t,q),x)
}
pub(super) closed spec fn reachable(p:Row,i:Slot,t:&TypeTable)->bool {
    feasible(p,t,Query::Layout,Node::Slot(i))
}
pub(super) closed spec fn local(p:Row,o:Object,t:&TypeTable,returns:bool)->bool {
    active(p,Node::Object(o)) && feasible(p,t,Query::Escape(returns),Node::Object(o))
}
pub(super) open spec fn lifetime(p:Row,o:Object,t:&TypeTable)->(bool,bool) {
    (local(p,o,t,true),local(p,o,t,false))
}
use crate::records::{Profile,empty,join};
type Write=(Selector,Row);
type Writes=Seq<Write>;
spec fn writes(p:Row,o:Object)->Writes {
    writers(p,o).map_values(|f:Fact| match f {
        Fact::Site(w)=>(w.property,published(p,w.at())),
        _=>arbitrary(),
    })
}
pub(super) closed spec fn values(t:&TypeTable,xs:Row)->Set<Ty> {
    t.data.flatten(xs.map_values(|f:Fact|arm(f)))
}
spec fn complete(t:&TypeTable,k:TyKind,xs:Writes)->bool {
    &&& k is RecordLiteral || k is ListLiteral || k is PromiseView
    &&& xs.all(|a:Write|plain(t,k,a))
    &&& forall |n| #[trigger] initializes(t,k,Some(n)) ==> terms(t,xs,Some(n)).0!=Set::empty()
}
impl Initial {
    spec fn accumulated(self,t:&TypeTable,k:TyKind,xs:Writes)->bool {
        &&& !(self is Fixed) ==> xs.all(|a:Write|plain(t,k,a))
        &&& match self {
            Initial::Fixed(shape,names)=>k==TyKind::Fixed(shape) && (shape matches Aggregate::Record(p) ==> names.ready(t.data.props(p))) &&
                xs.all(|a:Write|fits(t,shape,a.0,values(t,a.1))),
            Initial::Element(v)=>(k is ListLiteral || k is PromiseView) && v.valid() && v@==terms(t,xs,None),
            Initial::Record(r)=>k is RecordLiteral && r.valid() && forall |n| #![trigger r.has(n)] #![trigger r.values(n)] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(t,xs,Some(n)),
        }
    }
}
pub(super) closed spec fn history(p:Row,n:Node)->Row {
    p.filter(|f:Fact| owner(f)==Some(n))
}
spec fn writers(p:Row,o:Object)->Row {
    history(p,Node::Object(o))
}
spec fn initializes(t:&TypeTable,k:crate::TyKind,n:Option<crate::NameId>)->bool {
    match k {
        crate::TyKind::ListLiteral|crate::TyKind::PromiseView=>n is None,
        crate::TyKind::RecordLiteral(r)=>n matches Some(name) && t.data.props(r).any(|f:crate::ObjectProp|f.name==name),
        _=>false,
    }
}
spec fn writes_cell(a:Write,n:Option<crate::NameId>)->bool {
    match a.0 {
        Selector::Member(Part::Data,Property::Field(name))=>n==Some(name),
        Selector::Fulfilled=>a.1.len()>0 && n is None,
        Selector::Member(Part::Data,Property::Item(_) | Property::Element)=>n is None,
        _=>false,
    }
}
spec fn all_data(xs:Row)->bool {
    xs.all(|a:Fact| a matches Fact::Publish(_,Datum::Value(_)))
}
spec fn data(p:Row,i:Slot)->bool {
    all_data(published(p,i))
}
spec fn plain(t:&TypeTable,k:crate::TyKind,a:Write)->bool {
    if a.0 is Rejected || (a.0 is Fulfilled && a.1.len()==0) {k is PromiseView} else {
        &&& (a.0 is Fulfilled)==(k is PromiseView)
        &&& (exists |n| #[trigger] writes_cell(a,n) && initializes(t,k,n)) ||
            (k is ListLiteral && (a.0 matches Selector::Absent(Property::Item(_) | Property::Element)))
        &&& all_data(a.1) && values(t,a.1).len()>0
    }
}
spec fn terms(t:&TypeTable,xs:Writes,n:Option<crate::NameId>)->Profile {
    (xs.map_values(|w:Write| if writes_cell(w,n) {values(t,w.1)} else {Set::empty()}).to_set().flatten(),
     ISet::new(|c:Option<Child>|xs.all(|w:Write|writes_cell(w,n) ==> c is Some && evidence(w.1).child()==c)))
}
proof fn append_write(t:&TypeTable,xs:Writes,x:Write,n:Option<crate::NameId>)
    ensures terms(t,xs.push(x),n)==if writes_cell(x,n){
        join(terms(t,xs,n),values(t,x.1),evidence(x.1).child())
    } else {terms(t,xs,n)}
{
    broadcast use Seq::<_>::lemma_push_map_commute;
    let q=if writes_cell(x,n){join(terms(t,xs,n),values(t,x.1),evidence(x.1).child())}else{terms(t,xs,n)};
    assert(terms(t,xs.push(x),n).0 =~= q.0);
    assert forall |c| #[trigger] terms(t,xs.push(x),n).1.contains(c) <==> q.1.contains(c) by {
        crate::law::extend(xs,x,|w:Write|writes_cell(w,n) ==> c is Some && evidence(w.1).child()==c);
    }
    assert(terms(t,xs.push(x),n).1 =~= q.1);
}
spec fn presents(t:&TypeTable,k:TyKind,xs:Writes,b:Body)->bool {
    match b {
        Body::Promise(v)=>k is PromiseView && v@==terms(t,xs,None),
        Body::List(v)=>k is ListLiteral && v@==terms(t,xs,None),
        Body::Values(tags,r)=> k is RecordLiteral && tags@.len()==0 &&
            r.exact(|n|initializes(t,k,Some(n)),|n|terms(t,xs,Some(n))),
        _=>false,
    }
}
/// A layout determines every cell observation, including child identity.
spec fn exact(t:&TypeTable,k:TyKind,xs:Writes,b:Body)->bool {
    presents(t,k,xs,b) && forall |ys:Writes,n:Option<crate::NameId>| #[trigger] presents(t,k,ys,b) &&
        initializes(t,k,n) ==> terms(t,xs,n)==#[trigger] terms(t,ys,n)
}
proof fn unique(t:&TypeTable,k:TyKind,xs:Writes,b:Body)
    requires presents(t,k,xs,b)
    ensures exact(t,k,xs,b)
{
    if let Body::Values(_,r)=b {
        assert forall |n| #[trigger] initializes(t,k,Some(n)) implies r.has(n) by {}
    }
}
/// Null and undefined affect presence. They cannot supply a competing allocation.
spec fn payload(t:&TypeTable,f:Fact)->bool {
    !(f matches Fact::Publish(_,Datum::Value(v)) &&
        matches!(t.form(v.ty),TyKind::Void|TyKind::Null|TyKind::Bottom|TyKind::Never))
}
spec fn resident(p:Row,i:Slot,t:&TypeTable)->Evidence {
    evidence(published(p,i).filter(|f|payload(t,f)))
}
pub(super) open spec fn retains(p:Row,i:Slot,t:&TypeTable,s:Storage)->bool {
    safe(p,i,t,s) && (s is Fixed || s is Composite ==> reachable(p,i,t))
}
pub(super) type Layout=Carrier<Storage>;
spec fn restored(p:Row,i:Slot,t:&TypeTable,base:Layout,next:Layout)->bool {
    let v=resident(p,i,t).child();
    let x=v.unwrap();
    let k=t.form(x.ty);
    let xs=writes(p,Object::Local(x.origin));
    if v is Some && complete(t,k,xs) {
        next.absent==base.absent && linked(p,t,next.present,x) &&
        (next.present matches Storage::Composite(b,_) && exact(t,k,xs,*b))
    } else {next==base}
}
spec fn selection(p:Row,i:Slot,t:&TypeTable,out:Layout,kept:bool)->bool {
    &&& reachable(p,i,t) == !crate::law::reachable(reasons(p,t,Query::Layout),Node::Slot(i))
    &&& retains(p,i,t,out.present)
    &&& exists |s:Seq<Ty>,d:Layout,c:Layout|
        #[trigger] t.stores(s,d) && s.to_set()==alternatives(p,i,t) && #[trigger] restored(p,i,t,d,c) &&
        kept==retains(p,i,t,c.present) && out==if kept {c} else {Carrier{present:Storage::Typed(t.registers.dynamic),absent:c.absent}}
}
pub(super) closed spec fn assigned<I:Interner>(p:Row,i:Slot,t:&TypeTable,v:RegisterPlan,kept:bool,d:Layout)->bool {
    &&& selection(p,i,t,d,kept) && crate::construction::installed::<I>(t,d,v.site.storage)
    &&& v.addressing.exact(t,d)
    &&& if d.present==Storage::Typed(t.registers.dynamic) {
        v.site.storage==t.registers.dynamic && !v.optional
    } else {
        v.optional==(d.absent is Some)
    }
}
pub(super) open spec fn chooses<I:Interner>(p:Row,i:Slot,t:&TypeTable,n:Need,v:RegisterPlan,kept:bool)->bool {
    &&& v.source==i && v.kept==kept && v.addressing.valid() && v.site.simulates() && n.boundary(v.site.access)
    &&& permitted::<I>(p,i,t,n,v,kept)
}
pub(super) closed spec fn permitted<I:Interner>(p:Row,i:Slot,t:&TypeTable,n:Need,v:RegisterPlan,kept:bool)->bool {
    &&& exists |d:Layout| #[trigger] assigned::<I>(p,i,t,v,kept,d)
    &&& exists |s:Seq<Ty>,a:crate::types::Access| #[trigger] t.authorizes(s,n,a) && s.to_set()==alternatives(p,i,t) &&
        v.site.access==match n {Need::Guest(ty) if !kept=>crate::types::Access::Guard(ty),_=>a}
}
impl RegisterPlan {
    pub(super) open spec fn authorized<I:Interner>(self,p:Row,t:&TypeTable)->bool {
        exists |n:Need| #[trigger] chooses::<I>(p,self.source,t,n,self,self.kept)
    }
}
spec fn listed(p:Row,t:&TypeTable,m:&Recipes,o:Object,ty:Ty)->bool {
    let k=t.form(ty);
    let xs=writes(p,o);
    let i=o.address(ty);
    &&& (m@.contains_key(i) && (m@[i] matches Some(Checked::Fixed))) == (k matches TyKind::Fixed(a) && permits(p,o,t,a))
    &&& (m@.contains_key(i) && (m@[i] matches Some(Checked::Projected(_)))) == complete(t,k,xs)
    &&& m@.contains_key(i) ==> (m@[i] matches Some(Checked::Projected(b)) ==>
        exact(t,k,xs,*b))
}
spec fn catalog(p:Row,t:&TypeTable,m:&Recipes,len:int)->bool {
    &&& hash_map_inv(m)
    &&& forall |j:int| 0<=j<len ==> (#[trigger] p[j] matches Fact::Publish(_,Datum::Value(v))
        ==> (crate::member::identity(v) matches Some(o) ==> listed(p,t,m,o,v.ty)))
    &&& forall |o:Object,ty:Ty| #[trigger] m@.contains_key(o.address(ty)) ==> listed(p,t,m,o,ty)
}
spec fn linked(p:Row,t:&TypeTable,s:Storage,c:Child)->bool {
    s matches Storage::Composite(b,Some(a)) && a.root==c && catalog(p,t,&a.recipes,p.len() as int) &&
        a.recipes@.contains_key(c.address()) && (a.recipes@[c.address()] matches Some(Checked::Projected(r)) && r==b)
}
pub(super) open spec fn safe(log:Row,i:Slot,t:&TypeTable,storage:Storage)->bool {
    storage matches Storage::Fixed(s) ==> published(log,i).all(|a:Fact| valid_origin(log,a,t,s))
}
pub(super) broadcast proof fn unrelated(p:Row,a:Fact,i:Node)
    requires owner(a)!=Some(i)
    ensures #[trigger] history(p.push(a),i)==history(p,i)
{}
pub(super) open spec fn published(log:Row,i:Slot)->Row {
    history(log,Node::Slot(i))
}
pub(super) closed spec fn valid_origin(log:Row,a:Fact,t:&TypeTable,shape:Aggregate)->bool {
    a matches Fact::Publish(_,Datum::Value(v)) ==> (crate::member::identity(v) matches Some(o) ==>
        permits(log,o,t,shape))
}
pub(super) open spec fn fits(t:&TypeTable,shape:Aggregate,selector:Selector,values:Set<Ty>)->bool {
    let fits=|ty:Ty| t.admits_set(ty,values);
    match shape {
        Aggregate::Array(e)=>selector matches Selector::Member(Part::Data,Property::Item(_) | Property::Element) && fits(e),
        Aggregate::Tuple(r)=>selector matches Selector::Member(Part::Data,Property::Item(j)) &&
            j<t.members(r).len() && fits(t.members(r)[j as int]),
        Aggregate::Record(p)=>exists |f:crate::ObjectProp| #[trigger] t.data.props(p).contains(f) &&
            selector==Selector::Member(Part::Data,Property::Field(f.name)) && fits(f.ty),
    }
}
pub(super) closed spec fn permits(log:Row,o:Object,t:&TypeTable,shape:Aggregate)->bool {
    writes(log,o).all(|w:Write| fits(t,shape,w.0,values(t,w.1)))
}
pub(super) open spec fn owner(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(i,_)=>Some(Node::Slot(i)),
        Fact::Site(w) if w.port is Write=>Some(Node::Object(w.object)),
        _=>None,
    }
}
spec fn address(p:Row,x:Node)->int {
    p.index_of(history(p,x)[0])
}
spec fn policy(p:Row,b:Seq<bool>,q:Query)->Policy {
    |n:Node| if active(p,n) { b[address(p,n)] } else { !(q is Escape) }
}
broadcast proof fn representative(p:Row,n:Node)
    ensures active(p,n) ==> 0<=#[trigger] address(p,n)<p.len() && owner(p[address(p,n)])==Some(n)
{
    if active(p,n) {
        let f=history(p,n)[0];
        p.lemma_filter_contains_rev(|a:Fact|owner(a)==Some(n),f);
    }
}
proof fn has_source(p:Row,i:int)
    requires 0<=i<p.len()
    ensures owner(p[i]) matches Some(n) ==> active(p,n)
{
    if let Some(n)=owner(p[i]) {
        p.lemma_filter_contains(|f:Fact|owner(f)==Some(n),i);
        assert(history(p,n).len()>0);
    }
}

spec fn obeys(p:Row,t:&TypeTable,i:int,q:Query,keep:Policy)->bool {
    forall |x:Node,y:Option<Node>| #[trigger] reason(p,t,i,q,x,y) && keep(x) ==> (y matches Some(z) && keep(z))
}
spec fn allowed(p:Row,t:&TypeTable,b:Seq<bool>,n:int,q:Query)->bool {
    b.len()==p.len() && forall |i:int| #![trigger p[i]] #![trigger obeys(p,t,i,q,policy(p,b,q))] 0<=i<n ==>
      obeys(p,t,i,q,policy(p,b,q))
}
spec fn solved(p:Row,t:&TypeTable,b:Seq<bool>,q:Query)->bool {
    &&& b.len()==p.len()
    &&& forall |n:Node| #![trigger feasible(p,t,q,n)] #![trigger policy(p,b,q)(n)]
        policy(p,b,q)(n)==((active(p,n) || !(q is Escape)) && feasible(p,t,q,n))
        && feasible(p,t,q,n)==!crate::law::reachable(reasons(p,t,q),n)
}
proof fn reflects(p:Row,t:&TypeTable,b:Seq<bool>,q:Query)
    requires allowed(p,t,b,p.len() as int,q),
        forall |c:Seq<bool>| #[trigger] allowed(p,t,c,p.len() as int,q) ==> crate::dependencies::subset(c,b)
    ensures solved(p,t,b,q)
{
    let r=reasons(p,t,q);
    broadcast use representative;
    let candidate=policy(p,b,q);
    assert(stable(r,candidate));
    assert forall |x:Node| #[trigger] candidate(x)==((active(p,x) || !(q is Escape)) && feasible(p,t,q,x))
        && feasible(p,t,q,x)==!crate::law::reachable(r,x) by {
        obstruction(r,x);
        if feasible(p,t,q,x) {
            let keep=choose |keep:Policy| stable(r,keep) && keep(x);
            let c=p.map_values(|f:Fact| owner(f) matches Some(n) ==> keep(n));
            let v=policy(p,c,q);
            assert forall |j:int,a:Node,y:Option<Node>| 0<=j<p.len() && #[trigger] reason(p,t,j,q,a,y)
                && v(a) implies y matches Some(z) && v(z) by {
                has_source(p,j);
                assert(r(a,y));
            }
            assert(allowed(p,t,c,p.len() as int,q));
            assert(crate::dependencies::subset(c,b));
            if active(p,x) {assert(v(x));assert(candidate(x));}
        }
    }
}
impl Lifetimes {
    pub(super) closed spec fn valid(self,x:Index,t:&TypeTable)->bool {
        solved(x@,t,self.confined@,Query::Escape(true))
            && solved(x@,t,self.deferred@,Query::Escape(false))
    }
}
impl Checks {
    pub(super) closed spec fn book(&self)->&Recipes { &*self.recipes }
    pub(super) closed spec fn solves(self,x:Index,t:&TypeTable,q:Query)->bool {
        solved(x@,t,self.kept@,q)
    }
    pub(super) closed spec fn current(self,x:Index,t:&TypeTable)->bool {
        crate::root::current(&self.fields,t) && self.solves(x,t,Query::Layout) && catalog(x@,t,&self.recipes,x@.len() as int)
    }
}
pub(super) open spec fn alternatives(log:Row,i:Slot,t:&TypeTable)->Set<Ty> {
    values(t,published(log,i))
}
impl Index {
    pub(super) closed spec fn directory(self)->Positions { self.positions }
    pub(super) open spec fn same(self,y:Index)->bool {
        &&& self.directory()==y.directory()
        &&& self@==y@
        &&& self.probes()==y.probes()
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> y.valid(t)
        &&& forall |c:Checks,t:&TypeTable| #[trigger] c.current(self,t) ==> c.current(y,t)
        &&& forall |c:Lifetimes,t:&TypeTable| #[trigger] c.valid(self,t) ==> c.valid(y,t)
    }
    pub(super) proof fn finite(self,t:&TypeTable) requires self.valid(t) ensures self@.len()<=usize::MAX {reveal(indexed);}
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        crate::root::current(&self.fields,t) && self@.no_duplicates() && hash_map_inv(&self.positions) && indexed(self@,self.positions@,t)
    }
    pub(super) closed spec fn reads(self)->Row {self.entries@.reads}
    pub(super) closed spec fn probes(self)->nat {self.entries@.offers}
    pub(super) open spec fn recorded(self,z:Self,a:Fact,visited:Option<usize>,q:Agenda,r:Agenda,t:&TypeTable)->bool {
        let fresh=visited is Some;
        let out=if fresh {partners(self@,a,t)} else {Seq::empty()};
        &&& fresh == !self@.contains(a) && z.valid(t) && z@.len()<=usize::MAX
        &&& z@ == if fresh {self@.push(a)} else {self@}
        &&& transition(t,facts(self@),a,q@,r@)
        &&& if fresh {visited->Some_0==out.len() && r.size()==q.size()+deliveries(self@,a,t) && r.size()<=q.size()+out.len()+unary(a)} else {r==q}

        &&& z.probes()==self.probes()+1 && z.reads()==self.reads()+out
    }
}
/// A cursor separates earlier offsets from those still to visit.
spec fn cursor(x:List,i:int,n:int)->bool {
    0<=i<=x.len() && (i>0 ==> x[i-1]<n) && (i<x.len() ==> n<=x[i])
}

proof fn gap(p:Row,t:&TypeTable,a:Fact,x:List,y:List,i:int,j:int,lo:int,hi:int,q:Facts,r:Facts)
    requires image(t,a,facts(p.take(lo)),q,r),!p.contains(a),selected(p,|b:Fact|a.candidate(t,b),x,y),0<=lo<=hi<=p.len(),
        cursor(x,i,lo),cursor(y,j,lo),cursor(x,i,hi),cursor(y,j,hi)
    ensures partners(p.take(hi),a,t)==partners(p.take(lo),a,t),
        deliveries(p.take(hi),a,t)==deliveries(p.take(lo),a,t),
        image(t,a,facts(p.take(hi)),q,r)
    decreases hi
{
    if hi>lo {
        gap(p,t,a,x,y,i,j,lo,hi-1,q,r);
        let k=(hi-1) as usize;
        if x.contains(k) {let h=x.index_of(k);assert(false);}
        if y.contains(k) {let h=y.index_of(k);assert(false);}
        let b=p[hi-1];
        assert(!a.candidate(t,b));
        if fires(t,a,b) {a.covers(b,t,choose |z:Fact|interaction(t,a,b,z));}
        p.lemma_take_succ_push(hi-1);
        assert forall |z:Facts| #[trigger] r.subset_of(z) <==> (q<=z && crate::fact::covers(t,a,facts(p.take(hi)),z))
            by {assert(r.subset_of(z) <==> (q<=z && crate::fact::covers(t,a,facts(p.take(hi-1)),z)));}

    }
}
impl Fact {
    pub(super) proof fn covers(self,b:Self,t:&TypeTable,f:Self)
        requires crate::fact::interaction(t,self,b,f),self!=b
        ensures self.candidate(t,b)
    {
        broadcast use crate::adapters::interned;
        reveal(Fact::candidate);
        if let (Fact::Site(a),Fact::Site(r),Fact::Consume(i,crate::fact::Use::Copy(j)))=(self,b,f) {
            assert(a.pair(r,t,i,j));
        }
    }
}
}

verus! {
pub(super) broadcast proof fn distinct(x:Node,y:Node)
    ensures #[trigger] x.bucket()==#[trigger] y.bucket() ==> x==y
{}
}
