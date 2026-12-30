use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::{ordered,adapters::Trace};
use crate::fact::{interaction,trace,sound,derived,closed,solution,facts,Facts};
use crate::law::{Match,row};
broadcast use {Seq::<_>::to_set_ensures,crate::unions::flattening,vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push,Seq::<_>::lemma_take_len};
type Row=Seq<Fact>;
type Ledger=Trace<Fact>;
spec fn candidates(t:&TypeTable)->Match<Fact> { |a:Fact,b:Fact|a.candidate(t,b) }
spec fn productive(t:&TypeTable)->Match<Fact> {
    |a:Fact,b:Fact| exists |f:Fact| #[trigger] interaction(t,a,b,f)
}
broadcast proof fn symmetric(t:&TypeTable,a:Fact,b:Fact,f:Fact)
    requires #[trigger] interaction(t,a,b,f)
    ensures interaction(t,b,a,f), a!=b, a.candidate(t,b), b.candidate(t,a)
{
    broadcast use crate::adapters::interned;
    reveal(Fact::candidate);
    reveal(interaction);
}
spec fn work(h:Row,m:Match<Fact>)->nat {
    crate::law::total(crate::law::arrivals(h),|r:(Row,Fact)|row(r.0,r.1,m).len())
}
spec fn effect(t:&TypeTable,h:Row,a:Fact,f:Fact)->bool {
    exists |b:Fact| h.contains(b) && #[trigger] interaction(t,a,b,f)
}
pub(super) closed spec fn observed(t:&TypeTable,l:Ledger,r:Ledger,p:Row,a:Fact,visits:int)->bool {
    let seen=row(p,a,candidates(t));
    &&& l.items.is_prefix_of(r.items)
    &&& forall |f:Fact| #[trigger] r.items.contains(f) <==> l.items.contains(f) || effect(t,p,a,f)
    &&& r.reads==l.reads.push(a)+seen && visits==seen.len()
    &&& r.offers==l.offers+row(p,a,productive(t)).len()<=l.offers+seen.len()
}
/// Processing the admitted prefix proves both exact work and causal closure.
pub(super) ghost struct Cut { pub log:Ledger, pub seed:Row }
impl Cut {
    pub(super) open spec fn all(self)->Facts {facts(self.log.items).union(facts(self.seed))}
    pub(super) open spec fn seeded(self,z:Ledger)->bool {
        self.log.items.is_prefix_of(z.items) && self.all()==facts(z.items) &&
        z.offers==self.log.offers+self.seed.len() && z.reads==self.log.reads
    }
    spec fn paid(self,t:&TypeTable,z:Ledger,p:Row)->bool {
        let x=self.log;
        &&& x.items.is_prefix_of(p)
        &&& z.offers+work(x.items,productive(t))==x.offers+self.seed.len()+work(p,productive(t))
        &&& z.reads.len()+work(x.items,candidates(t))+x.items.len()==x.reads.len()+work(p,candidates(t))+p.len()
    }
    pub(super) closed spec fn progress(self,t:&TypeTable,z:Ledger,i:int)->bool {
        let p=z.items.take(i);
        &&& self.paid(t,z,p) && trace(t,self.all(),z.items) && self.all()<=facts(z.items)
        &&& forall |x:Fact,y:Fact,f:Fact| p.contains(x) && p.contains(y) && #[trigger] interaction(t,x,y,f) ==> z.items.contains(f)
    }
    pub(super) proof fn start(self,t:&TypeTable,z:Ledger)
        requires closed(t,facts(self.log.items)),self.seeded(z)
        ensures self.progress(t,z,self.log.items.len() as int)
    {
        assert(z.items.take(self.log.items.len() as int) =~= self.log.items);
    }
    pub(super) proof fn advance(self,t:&TypeTable,l:Ledger,r:Ledger,i:int,visits:usize)
        requires 0<=i<l.items.len(),self.progress(t,l,i),observed(t,l,r,l.items.take(i),l.items[i],visits as int),r.items.no_duplicates()
        ensures self.progress(t,r,i+1)
    {
        broadcast use {crate::law::charge,crate::law::after,symmetric};
        let h=l.items;
        let k=r.items;
        let p=h.take(i);
        let a=h[i];
        let z=k.take(i+1);
        assert(z =~= p.push(a));
        assert(self.log.items.is_prefix_of(z));
        assert forall |j:int| 0<=j<k.len() implies self.all().contains(#[trigger] k[j]) || derived(t,k.take(j),k[j]) by {
            if j<h.len() {assert(k.take(j) =~= h.take(j));assert(k[j]==h[j]);} else {
                if h.contains(k[j]) {let v=h.index_of(k[j]);assert(k[v]==k[j]);assert(false);}
                assert(effect(t,p,a,k[j]));
                assert(k.take(j).contains(a));
                assert(facts(p)<=facts(k.take(j)));
                assert(derived(t,k.take(j),k[j]));
            }
        }
        assert forall |x:Fact,y:Fact,f:Fact| z.contains(x) && z.contains(y) && #[trigger] interaction(t,x,y,f)
            implies k.contains(f) by {
            if x==a || y==a {assert(effect(t,p,a,f));}
        }
    }
    pub(super) closed spec fn saturated(self,t:&TypeTable,z:Ledger)->bool {
        let h=z.items;
        let start=self.log.items.len() as int;
        let s=self.all();
        &&& self.paid(t,z,h) && trace(t,s,h) && solution(t,s,facts(h))
        &&& forall |v:Row| #[trigger] trace(t,s,v) ==> facts(v)<=facts(h)
        &&& forall |i:int,j:int,k:int,m:Match<Fact>| 0<=i<=j<h.len() ==>
            #[trigger] crate::law::owner(h,start,k,m,h[j],h[i]) == (k==j && m(h[j],h[i]) && j>=start)
    }
    pub(super) proof fn finish(self,t:&TypeTable,z:Ledger)
        requires self.progress(t,z,z.items.len() as int),z.items.no_duplicates()
        ensures self.saturated(t,z),solution(t,self.all(),facts(z.items))
    {
        broadcast use crate::law::arrival;
        let h=z.items;
        let s=self.all();
        let out=facts(h);
        assert(h.take(h.len() as int) =~= h);
        assert(closed(t,out));
        assert forall |w:Facts| #[trigger] closed(t,w) && s<=w implies out<=w by {sound(t,s,h,w);}
        assert forall |v:Row| #[trigger] trace(t,s,v) implies facts(v)<=out by {sound(t,s,v,out);}
    }
}
pub(super) open spec fn live_origin(names:Seq<OriginId>,active:Seq<bool>,f:Fact)->Option<OriginId> {
    match f {
        Fact::Publish(_,Value{origin:Provenance::Object(alias),..})=>
            match crate::relation::owner(names,alias){
                Some(id) if id.0.0<active.len() && active[id.0.0 as int]=>Some(id),_=>None,
            },
        _=>None,
    }
}
/// One live allocation site determines the capture layout even when aliases
/// still carry names from retired specializations.
pub(super) open spec fn consensus(p:Seq<Fact>,names:Seq<OriginId>,active:Seq<bool>,out:Option<OriginId>)->bool {
    let owners=p.map_values(|f|live_origin(names,active,f));
    forall |i:OriginId| out==Some(i) <==> (owners.contains(Some(i)) &&
        forall |j:OriginId| #[trigger] owners.contains(Some(j)) ==> j==i)
}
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
            (Fact::Site(a),Fact::Site(z))=>a.storage()==z.storage() && (a.port is Read)!=(z.port is Read) &&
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
    match f { Fact::Publish(_,v)=>v.ty, _=>Ty::NEVER }
}
impl Fact {
    spec fn callable(self,t:&TypeTable,c:crate::body::Callee)->Option<crate::TemplateId> {
        use crate::{FuncIdentity::*,body::Callee};
        if let Fact::Publish(_,v)=self {
            let k=t.form(v.ty);
            match c {
                Callee::Direct(id)=>Some(id),
                Callee::Callback(..)=>match k {
                    TyKind::Func(Capturing(f)|Fresh(f)|Static(f))=>Some(f),
                    _=>None,
                },
                Callee::Override{shadowed,..}=>if k is Func {Some(shadowed)} else {None},
                Callee::Member{builtins,property} => {
                    let key=if k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_)) {
                        crate::body::Receiver::Array
                    } else if k is Literal || k==TyKind::Scalar(crate::Primitive::String) { crate::body::Receiver::Text } else {crate::body::Receiver::Native(v.ty)};
                    let arms=builtins@;
                    let selectors=arms.map_values(|p:(crate::body::Receiver,crate::TemplateId)| p.0);
                    Some(match selectors.index_of_first(key) {Some(i)=>arms[i].1,None=>property})
                },
            }
        } else {None}
    }
}
#[verifier::opaque]
spec fn offered(t:&TypeTable,f:Fact,c:crate::body::Callee)->bool {
    match c {
        crate::body::Callee::Override{expected,..}=>match f {
            Fact::Publish(_,v)=>v.origin!=Provenance::Missing && (match v.origin {Provenance::Inherited(o,n)=>expected!=Some((o,n)), _=>true}) &&
                matches!(t.form(v.ty),TyKind::Func(_)|TyKind::Dynamic|TyKind::Open|TyKind::Signature{..}|TyKind::ClassConstructor(_)),
            _=>true,
        },
        crate::body::Callee::Member{..}=>payload(t,f),
        _=>true,
    }
}
spec fn separates(c:crate::body::Callee,x:crate::TemplateId,y:crate::TemplateId,z:crate::TemplateId)->bool {
    match c {
        crate::body::Callee::Callback(_,Some((base,n)))=>{
            let bit=(z.0-base.0) as u32;
            let mask=1u32<<bit;
            &&& base.0<=z.0<base.0+n && bit<32
            &&& (x.0 & mask!=0)!=(y.0 & mask!=0)
            &&& forall |s:ISet<u32>| s.contains(x.0) && s.contains(y.0) ==> {
                let a=s.filter(|i:u32|i&mask!=0);
                let b=s.filter(|i:u32|i&mask==0);
                a!=s && b!=s && a.disjoint(b) && a.union(b) =~= s
            }
        },
        _=>false,
    }
}
spec fn refine(c:crate::body::Callee,x:crate::TemplateId,y:crate::TemplateId)->Option<crate::TemplateId>{
    let bit=(x.0^y.0).trailing_zeros();
    if let crate::body::Callee::Callback(_,Some((base,n)))=c {
        if bit<n && bit<32 && base.0+bit<=u32::MAX {Some(crate::TemplateId((base.0+bit) as u32))} else {None}
    } else {None}
}
spec fn classify(p:Row,t:&TypeTable,c:crate::body::Callee)->Targets {
    use Targets::*;
    let target=|f:Fact|f.callable(t,c);
    if p.len()==0 {Pending}
    else if !p.all(|f:Fact|target(f).is_some()) {Unknown}
    else {
        let first=target(p[0]);
        let rest=p.filter(|f|target(f)!=first);
        if rest.len()==0 {Single(first.unwrap())}
        else {Conflict(first.unwrap(),target(rest[0]).unwrap())}
    }
}
/// A homogeneous row calls its shared implementation. Two conflicting witnesses
/// split the row only on an observed difference.
#[verifier::opaque]
pub(super) closed spec fn dispatch(p:Row,t:&TypeTable,c:crate::body::Callee)->Option<crate::TemplateId> {
    match classify(p.filter(|f| offered(t,f,c)),t,c){
        Targets::Single(k)=>Some(k),
        Targets::Conflict(a,b)=>refine(c,a,b),
        Targets::Pending if p.len()>0 => match c {crate::body::Callee::Override{inherited,..}=>Some(inherited),_=>None},
        _=>None,
    }
}
pub(super) open spec fn evidence(v:Row)->Evidence {
        if v.len()==0 {Evidence::Pending} else if v.len()==1 {
            match v[0] {Fact::Publish(_,x)=>Evidence::One(x),_=>Evidence::Mixed}
        } else {Evidence::Mixed}
    }
/// Publication and mutation create the two directions of the same ownership graph.
pub(super) closed spec fn dependency(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(_,v)=>match crate::member::identity(v) {Some(o)=>Some(Node::Object(o)),None=>None},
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
    f matches Fact::Site(w) && w.port is Write && (w.storage() matches Object::Local(a) && a.0.0!=w.at().0.0)
}
spec fn active(p:Row,x:Node)->bool {
    history(p,x).len()>0
}
spec fn conflict(p:Row,t:&TypeTable,f:Fact)->bool {
    f matches Fact::Publish(_,v) && (crate::member::identity(v) matches Some(o) &&
        (t.form(v.ty) matches TyKind::Fixed(s) && !permits(p,o,t,s)))
}
use crate::law::{Rule,survives};
spec fn reason(p:Row,t:&TypeTable,i:int,q:Query,x:usize,y:Option<usize>)->bool {
    let a=p[i];
    owner(a) matches Some(source) && {
        let u=address(p,source) as usize;
        let v=match dependency(a) {
            Some(n) if active(p,n)=>Some(address(p,n) as usize),
            _=>None,
        };
        match q {
            Query::Escape(ret)=> (u==x && y is None && visible(source,ret)) ||
                (v==Some(x) && (y==Some(u) || y is None && crosses(a))),
            Query::Layout=> v is Some && (u==x && v==y ||
                v==Some(x) && y is None && conflict(p,t,a)),
        }
    }
}
pub(super) closed spec fn reasons(p:Row,t:&TypeTable,q:Query)->Rule<usize> {
    |x:usize,y:Option<usize>| exists |i:int| 0<=i<p.len() && #[trigger] reason(p,t,i,q,x,y)
}
pub(super) closed spec fn reachable(p:Row,i:Slot,t:&TypeTable)->bool {
    let n=Node::Slot(i);
    !active(p,n) || survives(reasons(p,t,Query::Layout),address(p,n) as usize)
}
pub(super) closed spec fn local(p:Row,o:Object,t:&TypeTable,returns:bool)->bool {
    let n=Node::Object(o);
    active(p,n) && survives(reasons(p,t,Query::Escape(returns)),address(p,n) as usize)
}
pub(super) open spec fn lifetime(p:Row,o:Object,t:&TypeTable)->(bool,bool) {
    (local(p,o,t,true),local(p,o,t,false))
}
use crate::records::{Profile,empty,join};
ghost struct Sample {
    values:Set<Ty>,
    single:Evidence,
}
impl TypeTable {
    spec fn sample(&self,v:Row)->Sample {
        Sample{values:self.data.flatten(v.map_values(|f:Fact|arm(f))),single:evidence(v)}
    }
}
type Write=(Selector,Sample);
type Writes=Seq<Write>;
spec fn writes(t:&TypeTable,p:Row,o:Object)->Writes {
    history(p,Node::Object(o)).map_values(|f:Fact| {
        let w=match f {Fact::Site(w)=>w,_=>arbitrary()};
        (w.property,t.sample(published(p,w.at())))
    })
}
spec fn complete(t:&TypeTable,k:TyKind,xs:Writes)->bool {
    &&& k is RecordLiteral || k is ListLiteral || k is PromiseView
    &&& xs.all(|a:Write|plain(t,k,a))
    &&& forall |n| #[trigger] initializes(t,k,Some(n)) ==> terms(t,xs,Some(n)).0.len()>0
}
spec fn accumulated(t:&TypeTable,k:TyKind,xs:Writes,body:Option<Body>,keys:&Columns,names:&Fields)->bool {
    match body {
        None=>k matches TyKind::Fixed(s) && (s matches Aggregate::Record(p) ==> names.ready(t.data.props(p))) &&
            xs.all(|a:Write|fits(t,s,a.0,a.1.values)),
        Some(b)=>xs.all(|a:Write|plain(t,k,a)) && presents(t,k,xs,b,keys),
    }
}
pub(super) closed spec fn history(p:Row,n:Node)->Row {
    p.filter(|f:Fact| owner(f)==Some(n))
}
spec fn initializes(t:&TypeTable,k:crate::TyKind,n:Option<crate::NameId>)->bool {
    match k {
        crate::TyKind::ListLiteral|crate::TyKind::PromiseView=>n is None,
        crate::TyKind::RecordLiteral(r)=>n matches Some(name) && t.data.props(r).any(|f:crate::ObjectProp|f.name==name),
        _=>false,
    }
}
/// A write contributes to one named field or the object's shared payload.
/// Rejections and unsettled promises contribute to neither.
spec fn destination(a:Write)->Option<Option<crate::NameId>> {
    match a.0 {
        Selector::Member(Part::Data,Property::Field(name))=>Some(Some(name)),
        Selector::Fulfilled if a.1.single !is Pending=>Some(None),
        Selector::Member(Part::Data,Property::Item(_) | Property::Element)=>Some(None),
        _=>None,
    }
}
spec fn plain(t:&TypeTable,k:crate::TyKind,a:Write)->bool {
    if a.0 is Rejected || (a.0 is Fulfilled && a.1.single is Pending) {k is PromiseView} else {
        &&& (a.0 is Fulfilled)==(k is PromiseView)
        &&& (destination(a) matches Some(n) && initializes(t,k,n)) ||
            (k is ListLiteral && (a.0 matches Selector::Absent(Property::Item(_) | Property::Element)))
        &&& a.1.values.len()>0
    }
}
#[verifier::opaque]
spec fn terms(t:&TypeTable,xs:Writes,n:Option<crate::NameId>)->Profile {
    xs.fold_left(empty(),|p:Profile,w:Write|if destination(w)==Some(n) {
        join(p,w.1.values,w.1.single.child())
    } else {p})
}
broadcast proof fn append_write(t:&TypeTable,xs:Writes,w:Write,n:Option<crate::NameId>)
    ensures #[trigger] terms(t,xs.push(w),n)==if destination(w)==Some(n) {
        join(terms(t,xs,n),w.1.values,w.1.single.child())
    } else {terms(t,xs,n)}
{
    reveal(terms);
    assert(xs.push(w).drop_last() =~= xs);
}
spec fn building(b:Body,m:&Columns)->bool {
    match b {
        Body::Promise(v)|Body::List(v)=>v.valid(),
        Body::Values(_,r)=>r.building(m),
        _=>false,
    }
}
spec fn presents(t:&TypeTable,k:TyKind,xs:Writes,b:Body,m:&Columns)->bool {
    building(b,m) && match b {
        Body::Promise(v)=>k is PromiseView && v@==terms(t,xs,None),
        Body::List(v)=>k is ListLiteral && v@==terms(t,xs,None),
        Body::Values(tags,r)=> k is RecordLiteral && tags@.len()==0 &&
            forall |n| #[trigger] r.column(m,n)==(initializes(t,k,Some(n)),terms(t,xs,Some(n))),
        _=>false,
    }
}
/// A layout determines every cell observation, including child identity.
#[verifier::opaque]
spec fn exact(t:&TypeTable,k:TyKind,xs:Writes,b:Body)->bool {
    (exists |m:&Columns| #[trigger] presents(t,k,xs,b,m)) && forall |ys:Writes,n:Option<crate::NameId>,u:&Columns|
        #[trigger] presents(t,k,ys,b,u) && initializes(t,k,n) ==> terms(t,xs,n)==#[trigger] terms(t,ys,n)
}
proof fn unique(t:&TypeTable,k:TyKind,xs:Writes,b:Body,m:&Columns)
    requires presents(t,k,xs,b,m)
    ensures exact(t,k,xs,b)
{
    reveal(exact);
    assert forall |ys:Writes,n:Option<crate::NameId>,u:&Columns| #[trigger] presents(t,k,ys,b,u) && initializes(t,k,n)
        implies terms(t,xs,n)==#[trigger] terms(t,ys,n) by {
        if let (Body::Values(_,r),Some(name))=(b,n) {r.common(m,u,name);}
    }
}
/// Null and undefined affect presence. They cannot supply a competing allocation.
spec fn payload(t:&TypeTable,f:Fact)->bool {
    !(f matches Fact::Publish(_,v) &&
        matches!(t.form(v.ty),TyKind::Void|TyKind::Null|TyKind::Bottom|TyKind::Never))
}
spec fn resident(p:Row,i:Slot,t:&TypeTable)->Evidence {
    evidence(published(p,i).filter(|f|payload(t,f)))
}
pub(super) open spec fn retains(p:Row,i:Slot,t:&TypeTable,s:Storage)->bool {
    safe(p,i,t,s) && (s is Fixed || s is Composite || s is Projected ==> reachable(p,i,t))
}
pub(super) type Layout=Carrier<Storage>;
spec fn restored(p:Row,i:Slot,t:&TypeTable,base:Layout,next:Layout)->bool {
    let v=resident(p,i,t).child();
    let x=v.unwrap();
    let k=t.form(x.ty);
    let xs=writes(t,p,Object::Local(x.origin));
    if v is Some && complete(t,k,xs) {
        next.absent==base.absent && next.present==Storage::Projected(x)
    } else {next==base}
}
spec fn selection(p:Row,i:Slot,t:&TypeTable,out:Layout,kept:bool)->bool {
    &&& reachable(p,i,t) == (!active(p,Node::Slot(i)) || !crate::law::reachable(reasons(p,t,Query::Layout),address(p,Node::Slot(i)) as usize))
    &&& retains(p,i,t,out.present)
    &&& exists |s:Seq<Ty>,d:Layout,c:Layout|
        #[trigger] t.stores(s,d) && s.to_set()==t.sample(published(p,i)).values && #[trigger] restored(p,i,t,d,c) &&
        kept==retains(p,i,t,c.present) && out==if kept {c} else {Carrier{present:Storage::Typed(t.registers.dynamic),absent:c.absent}}
}
pub(super) closed spec fn assigned<I:Interner>(p:Row,i:Slot,t:&TypeTable,v:RegisterPlan,kept:bool,d:Layout)->bool {
    &&& selection(p,i,t,d,kept)
    &&& exists |m:&Recipes| catalog(p,t,m,p.len() as int) &&
        #[trigger] crate::construction::installed::<I>(t,m,d,v.site.storage)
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
    &&& exists |s:Seq<Ty>,a:crate::types::Access| #[trigger] t.authorizes(s,n,a) && s.to_set()==t.sample(published(p,i)).values &&
        v.site.access==match n {Need::Guest(ty) if !kept=>crate::types::Access::Guard(ty),_=>a}
}
impl RegisterPlan {
    pub(super) open spec fn authorized<I:Interner>(self,p:Row,t:&TypeTable)->bool {
        exists |n:Need| #[trigger] chooses::<I>(p,self.source,t,n,self,self.kept)
    }
}
spec fn assessed(p:Row,t:&TypeTable,o:Object,k:TyKind,out:Option<Checked>)->bool {
    let xs=writes(t,p,o);
    &&& (out matches Some(Checked::Fixed)) == (k matches TyKind::Fixed(a) && permits(p,o,t,a))
    &&& (out matches Some(Checked::Projected(_))) == complete(t,k,xs)
    &&& out matches Some(Checked::Projected(b)) ==> exact(t,k,xs,*b)
}
spec fn listed(p:Row,t:&TypeTable,m:&Recipes,o:Object,ty:Ty)->bool {
    let i=o.address(ty);
    assessed(p,t,o,t.form(ty),if m@.contains_key(i) {m@[i]}else{None})
}
spec fn catalog(p:Row,t:&TypeTable,m:&Recipes,len:int)->bool {
    &&& hash_map_inv(m)
    &&& forall |j:int| 0<=j<len ==> (#[trigger] p[j] matches Fact::Publish(_,v)
        ==> (crate::member::identity(v) matches Some(o) ==> listed(p,t,m,o,v.ty)))
    &&& forall |o:Object,ty:Ty| #[trigger] m@.contains_key(o.address(ty)) ==> listed(p,t,m,o,ty)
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
    a matches Fact::Publish(_,v) ==> (crate::member::identity(v) matches Some(o) ==>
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
    writes(t,log,o).all(|w:Write| fits(t,shape,w.0,w.1.values))
}
pub(super) open spec fn owner(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(i,_)=>Some(Node::Slot(i)),
        Fact::Site(w) if w.port is Write=>Some(Node::Object(w.storage())),
        _=>None,
    }
}
spec fn address(p:Row,x:Node)->int {
    p.index_of(history(p,x)[0])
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

spec fn solved(p:Row,t:&TypeTable,b:Seq<bool>,q:Query)->bool {
    b.len()==p.len() && crate::dependencies::solves(b,reasons(p,t,q))
}
impl Lifetimes {
    pub(super) closed spec fn valid(self,p:Row,t:&TypeTable)->bool {
        solved(p,t,self.confined@,Query::Escape(true))
            && solved(p,t,self.deferred@,Query::Escape(false))
    }
}
impl Checks {
    pub(super) closed spec fn solves(self,p:Row,t:&TypeTable,q:Query)->bool {
        solved(p,t,self.kept@,q)
    }
    pub(super) closed spec fn current(self,p:Row,t:&TypeTable)->bool {
        crate::root::current(&self.fields,t) && self.solves(p,t,Query::Layout) && catalog(p,t,&self.recipes,p.len() as int)
    }
}
impl Index {
    pub(super) closed spec fn directory(self)->Positions { self.positions }
    pub(super) open spec fn same(self,y:Index)->bool {
        &&& self.directory()==y.directory()
        &&& self@==y@
        &&& self.probes()==y.probes()
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> y.valid(t)
    }
    pub(super) proof fn finite(self,t:&TypeTable) requires self.valid(t) ensures self@.len()<=usize::MAX,self@.no_duplicates() {reveal(indexed);}
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool { self.through(t,self@.len() as int) }
    pub(super) closed spec fn reads(self)->Row {self.entries@.reads}
    pub(super) closed spec fn probes(self)->nat {self.entries@.offers}
    pub(super) open spec fn log(self)->crate::adapters::Trace<Fact> {
        crate::adapters::Trace{items:self@,offers:self.probes(),reads:self.reads()}
    }
    pub(super) open spec fn cut(self,seed:Row)->Cut {
        Cut{log:self.log(),seed}
    }
    pub(super) closed spec fn through(self,t:&TypeTable,n:int)->bool {
        &&& crate::root::current(&self.fields,t) && self@.no_duplicates() && hash_map_inv(&self.positions)
        &&& 0<=n<=self@.len()<=usize::MAX && indexed(self@.take(n),self.positions@,t)
    }
    pub(super) proof fn drained(self,t:&TypeTable) requires self.through(t,self@.len() as int)
        ensures self.valid(t),self@.no_duplicates() {}
}
/// A cursor separates earlier offsets from those still to visit.
spec fn cursor(x:List,i:int,n:int)->bool {
    0<=i<=x.len() && (i>0 ==> x[i-1]<n) && (i<x.len() ==> n<=x[i])
}

proof fn gap(p:Row,t:&TypeTable,a:Fact,x:List,y:List,i:int,j:int,lo:int,hi:int,l:Trace<Fact>,r:Trace<Fact>)
    requires observed(t,l,r,p.take(lo),a,i+j),!p.contains(a),
        selected(p,|b:Fact|a.candidate(t,b),x,y),0<=lo<=hi<=p.len(),
        cursor(x,i,lo),cursor(y,j,lo),cursor(x,i,hi),cursor(y,j,hi)
    ensures observed(t,l,r,p.take(hi),a,i+j)
    decreases hi
{
    if hi>lo {
        gap(p,t,a,x,y,i,j,lo,hi-1,l,r);
        let k=(hi-1) as usize;
        if x.contains(k) {let h=x.index_of(k);assert(false);}
        if y.contains(k) {let h=y.index_of(k);assert(false);}
        let b=p[hi-1];
        assert(!a.candidate(t,b));
        broadcast use symmetric;
        assert(!productive(t)(a,b));
        p.lemma_take_succ_push(hi-1);
    }
}
}

verus! {
pub(super) broadcast proof fn distinct(x:Node,y:Node)
    ensures #[trigger] x.bucket()==#[trigger] y.bucket() ==> x==y
{}
}
