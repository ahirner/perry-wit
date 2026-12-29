use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::{ordered,types::Decision};
use crate::fact::{fires,interaction,image,transition,Facts,facts};
broadcast use {Seq::<_>::to_set_ensures,crate::unions::flattening,vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push,Seq::<_>::lemma_take_len};
pub(super) open spec fn rescan(start:nat,n:nat,frames:usize,reads:int)->bool {
    if frames>0 && start<n { n<=reads<=2*n } else {reads==0}
}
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
spec fn adds(t:&TypeTable,a:Fact,b:Fact,q:Facts,r:Facts)->bool {
    crate::law::generated(q,r,|c:Facts|forall |f:Fact| #[trigger] interaction(t,a,b,f) ==> c.contains(f))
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
spec fn appended(m:Posts,z:Posts,key:Bucket,n:usize) -> bool {
    forall |k:Bucket| #[trigger] offsets(z,k) == if k == key { offsets(m,k).push(n) } else { offsets(m,k) }
}
impl Access {
    spec fn class(self,t:&TypeTable)->Option<Property> {
        use Property::*;
        let key=match self.property {
            Selector::Member(_,k) | Selector::Own(_,k) | Selector::Has(k)
            | Selector::Absent(k) | Selector::Reconfigured(k) => Some(k),
            _=>None,
        };
        match key {
            Some(Field(n)) => match crate::array_position(t.spelling(n)) {Some(i)=>Some(Item(i)), None=>Some(Field(n))},
            Some(Item(_) | Symbol(_))=>key,
            _=>None,
        }
    }
}
impl Fact {
    spec fn key(self,t:&TypeTable)->int {
        match self {
            Self::Site(a)=>match a.class(t) {
                Some(Property::Field(n))=>TEXT+STRIDE*n.0,
                Some(Property::Item(i))=>ITEM+STRIDE*i,
                Some(Property::Symbol(n))=>SYMBOL+STRIDE*n.0,
                _=>COMPUTED as int,
            },
            _=>0,
        }
    }
    spec fn posts(self,t:&TypeTable,k:Bucket)->bool {
        let (g,s)=self.lane();
        k.0==g && (k.1==s || k.1==s+self.key(t))
    }
    #[verifier::opaque]
    pub(super) closed spec fn candidate(self,t:&TypeTable,b:Self)->bool {
        match (self,b) {
            (Fact::Publish(i,_),Fact::Consume(j,_)) | (Fact::Consume(j,_),Fact::Publish(i,_))=>i==j,
            (Fact::Site(a),Fact::Site(z))=>a.object==z.object && (a.port is Read)!=(z.port is Read) &&
                (a.class(t) is None || z.class(t) is None || a.class(t)==z.class(t)),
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
    pub(super) open spec fn evidence(v:Row)->Evidence {
        if v.len()==0 {Evidence::Pending} else if v.len()==1 {
            match v[0] {Fact::Publish(_,Datum::Value(x))=>Evidence::One(x),_=>Evidence::Mixed}
        } else {Evidence::Mixed}
    }
/// A slot can only keep native references to objects whose entire write graph is consistent.
type Policy=Keep<Node>;
/// Publication and mutation create the two directions of the same ownership graph.
spec fn dependency(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(_,Datum::Value(v))=>match crate::member::identity(v) {Some(o)=>Some(Node::Object(o)),None=>None},
        Fact::Site(w) if w.port is Write=>Some(Node::Slot(w.at())),
        _=>None,
    }
}
spec fn visible(n:Node,returns:bool)->bool {
    use crate::relation::Place;
    match n {
        Node::Object(o)=>o is Exposed,
        Node::Slot(i)=>{
            let env=InstanceId(i.0.0).env();
            returns && i==env(Place::Result) || i==env(Place::Exception) || i==env(Place::Outside)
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
        (t.form(v.ty).aggregate() matches Some(s) && !permits(p,o,t,s)))
}
use crate::law::{Rule,Keep,stable,survives,obstruction};
spec fn obligations(p:Row,t:&TypeTable,k:int,q:Query,ok:Rule<Node>)->bool {
    let a=p[k];
    owner(a) matches Some(x) ==> match q {
        Query::Escape(ret)=>{
            &&& visible(x,ret) ==> ok(x,None)
            &&& crosses(a) ==> ok(dependency(a).unwrap(),None)
            &&& dependency(a) matches Some(y) ==> ok(y,Some(x))
        },
        Query::Layout=>{
            &&& dependency(a) matches Some(y) ==> ok(x,Some(y))
            &&& conflict(p,t,a) ==> ok(dependency(a).unwrap(),None)
        },
        Query::Changed(j)=>{
            &&& k>=j ==> ok(x,None)
            &&& dependency(a) matches Some(y) ==> ok(x,Some(y)) && (active(p,y) ==> ok(y,Some(x)))
        },
    }
}
spec fn respects(p:Row,t:&TypeTable,k:int,q:Query,v:Policy)->bool {
    obligations(p,t,k,q,|x:Node,y:Option<Node>| v(x) ==> (y matches Some(z) && v(z)))
}
spec fn coherent(p:Row,t:&TypeTable,q:Query,keep:Policy)->bool {
    forall |i:int| #![trigger p[i]] #![trigger respects(p,t,i,q,keep)] 0<=i<p.len() ==> respects(p,t,i,q,keep)
}
spec fn feasible(p:Row,t:&TypeTable,q:Query,x:Node)->bool {
    exists |keep:Policy| #[trigger] coherent(p,t,q,keep) && keep(x)
}
pub(super) closed spec fn reachable(p:Row,i:Slot,t:&TypeTable)->bool {
    feasible(p,t,Query::Layout,Node::Slot(i))
}
#[verifier::opaque]
pub(super) closed spec fn reasons(p:Row,t:&TypeTable,q:Query)->crate::law::Rule<Node> {
    |x:Node,y:Option<Node>| exists |k:int| #![trigger p[k]] 0<=k<p.len() &&
        !obligations(p,t,k,q,|a:Node,b:Option<Node>| x!=a || y!=b)
}
pub(super) closed spec fn local(p:Row,o:Object,t:&TypeTable,returns:bool)->bool {
    active(p,Node::Object(o)) && !crate::law::blocked(reasons(p,t,Query::Escape(returns)),Node::Object(o))
}
pub(super) open spec fn lifetime(p:Row,o:Object,t:&TypeTable)->(bool,bool) {
    (local(p,o,t,true),local(p,o,t,false))
}
proof fn trace(p:Row,t:&TypeTable,q:Query,x:Node)
    ensures feasible(p,t,q,x) == !crate::law::blocked(reasons(p,t,q),x)
{
    reveal(reasons);
    let r=reasons(p,t,q);
    assert forall |m:Policy| #![trigger coherent(p,t,q,m)] #![trigger stable(r,m)] coherent(p,t,q,m) <==> stable(r,m) by {
        if stable(r,m) {
            assert forall |k:int| 0<=k<p.len() implies #[trigger] respects(p,t,k,q,m) by {
                if let Some(a)=crate::index::owner(p[k]) {
                    assert(r(a,None) ==> !m(a));
                    if let Some(b)=dependency(p[k]) {
                        assert(r(b,Some(a)) ==> (m(b) ==> m(a)));
                        assert(r(a,Some(b)) ==> (m(a) ==> m(b)));
                        assert(r(b,None) ==> !m(b));
                    }
                }
            }
        }
    }
    obstruction(r,x);
    assert(survives(r,x)==feasible(p,t,q,x));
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
    &&& k is RecordLiteral || k is ListLiteral
    &&& xs.all(|a:Write|plain(t,k,a))
    &&& forall |n| #[trigger] initializes(t,k,Some(n)) ==> terms(t,xs,Some(n)).0!=Set::empty()
}
impl Initial {
    spec fn accumulated(self,t:&TypeTable,k:TyKind,xs:Writes)->bool {
        &&& xs.all(|a:Write|plain(t,k,a))
        &&& match self {
            Initial::List(v)=>k is ListLiteral && v.valid() && v@==terms(t,xs,None),
            Initial::Record(r)=>k is RecordLiteral && r.valid() && forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(t,xs,Some(n)),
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
        crate::TyKind::ListLiteral=>n is None,
        crate::TyKind::RecordLiteral(r)=>n matches Some(name) && t.data.props(r).any(|f:crate::ObjectProp|f.name==name),
        _=>false,
    }
}
spec fn writes_cell(a:Write,n:Option<crate::NameId>)->bool {
    match a.0 {
        Selector::Member(Part::Data,Property::Field(name))=>n==Some(name),
        Selector::Member(Part::Data,Property::Item(_) | Property::Element)=>n is None,
        _=>false,
    }
}
spec fn all_data(xs:Row)->bool {
    xs.all(|a:Fact| a matches Fact::Publish(_,Datum::Value(v)) && v.origin !is Missing)
}
spec fn data(p:Row,i:Slot)->bool {
    all_data(published(p,i))
}
spec fn plain(t:&TypeTable,k:crate::TyKind,a:Write)->bool {
    &&& exists |n| #[trigger] writes_cell(a,n) && initializes(t,k,n)
    &&& all_data(a.1) && values(t,a.1).len()>0
}
spec fn agrees(w:Write,n:Option<crate::NameId>,c:Option<Child>)->bool {
    writes_cell(w,n) ==> (c matches Some(i) && evidence(w.1)==Evidence::One(Value{ty:i.ty,origin:Provenance::Object(i.origin)}))
}
spec fn terms(t:&TypeTable,xs:Writes,n:Option<crate::NameId>)->Profile {
    (xs.map_values(|w:Write| if writes_cell(w,n) {values(t,w.1)} else {Set::empty()}).to_set().flatten(),
     ISet::new(|c:Option<Child>|xs.all(|w:Write|agrees(w,n,c))))
}
proof fn append_write(t:&TypeTable,xs:Writes,x:Write,n:Option<crate::NameId>,child:Option<Child>)
    requires child==match evidence(x.1) {
        Evidence::One(Value{ty,origin:Provenance::Object(origin)})=>Some(Child{ty,origin}),_=>None,
    }
    ensures terms(t,xs.push(x),n)==if writes_cell(x,n){join(terms(t,xs,n),values(t,x.1),child)}else{terms(t,xs,n)}
{
    broadcast use Seq::<_>::lemma_push_map_commute;
    let q=if writes_cell(x,n){join(terms(t,xs,n),values(t,x.1),child)}else{terms(t,xs,n)};
    assert(terms(t,xs.push(x),n).0 =~= q.0);
    assert forall |c| #[trigger] terms(t,xs.push(x),n).1.contains(c) <==> q.1.contains(c) by {
        crate::law::extend(xs,x,|w:Write|agrees(w,n,c));
    }
    assert(terms(t,xs.push(x),n).1 =~= q.1);
}
spec fn projected(t:&TypeTable,k:crate::TyKind,xs:Writes,s:Storage)->bool {
    s matches Storage::Composite(b,_) && match *b {
        crate::choice::Body::List(v)=>k is ListLiteral && v@==terms(t,xs,None),
        crate::choice::Body::Values(tags,r)=> {
            &&& k is RecordLiteral && tags@.len()==0
            &&& r.exact(|n|initializes(t,k,Some(n)),|n|terms(t,xs,Some(n)))
        },
        _=>false,
    }
}
/// A column may name a child only when every contributing publication agrees.
spec fn unanimous(xs:Writes,n:Option<crate::NameId>,v:Value)->bool {
    &&& v.origin is Object
    &&& xs.any(|w:Write|writes_cell(w,n))
    &&& xs.all(|w:Write|writes_cell(w,n) ==> evidence(w.1)==Evidence::One(v))
}
/// The recipe must distinguish histories with different child identities.
spec fn recoverable(t:&TypeTable,k:TyKind,xs:Writes,s:Storage)->bool {
    forall |ys:Writes,n:Option<crate::NameId>,v:Value|
        #[trigger] projected(t,k,ys,s) && complete(t,k,ys) && initializes(t,k,n) ==>
        (unanimous(xs,n,v)==#[trigger] unanimous(ys,n,v))
}
proof fn candidate(t:&TypeTable,xs:Writes,n:Option<crate::NameId>,c:Child)
    ensures unanimous(xs,n,Value{ty:c.ty,origin:Provenance::Object(c.origin)})==
        (terms(t,xs,n).1.contains(Some(c)) && !terms(t,xs,n).1.contains(None))
{
    let v=Value{ty:c.ty,origin:Provenance::Object(c.origin)};
    assert((|w:Write|agrees(w,n,Some(c))) =~= (|w:Write|writes_cell(w,n) ==> evidence(w.1)==Evidence::One(v)));
    if !xs.any(|w:Write|writes_cell(w,n)) {
        assert forall |i:int| 0<=i<xs.len() implies agrees(#[trigger] xs[i],n,None) by {assert(!(|w:Write|writes_cell(w,n))(xs[i]));}
    }
}
proof fn unique(t:&TypeTable,k:TyKind,xs:Writes,s:Storage)
    requires projected(t,k,xs,s)
    ensures recoverable(t,k,xs,s)
{
    assert forall |ys:Writes,n:Option<crate::NameId>,v:Value|
        #[trigger] projected(t,k,ys,s) && complete(t,k,ys) && initializes(t,k,n) implies
        (unanimous(xs,n,v)==#[trigger] unanimous(ys,n,v)) by {
        if let Storage::Composite(b,_)=s {
            if let crate::choice::Body::Values(_,r)=*b {
                r.field(|i|initializes(t,k,Some(i)),|i|terms(t,xs,Some(i)),|i|terms(t,ys,Some(i)),n.unwrap());
            }
        }
        assert(terms(t,xs,n)==terms(t,ys,n));
        if let Provenance::Object(origin)=v.origin {
            let c=Child{origin,ty:v.ty};
            candidate(t,xs,n,c);
            candidate(t,ys,n,c);
        }
    }
}
pub(super) closed spec fn precise(p:Row,i:Slot,t:&TypeTable,s:Storage)->bool {
    evidence(published(p,i)) matches Evidence::One(v) ==> (crate::member::identity(v) matches Some(Object::Local(id)) ==> {
        let k=t.form(v.ty);
        let xs=writes(p,Object::Local(id));
        reachable(p,i,t) && complete(t,k,xs)
        ==> projected(t,k,xs,s) && recoverable(t,k,xs,s)
    })
}
pub(super) open spec fn retains(p:Row,i:Slot,t:&TypeTable,s:Storage)->bool {
    safe(p,i,t,s) && (s is Fixed || s is Composite ==> reachable(p,i,t))
}
pub(super) closed spec fn proposal(log:Row,i:Slot,t:&TypeTable,d:Decision,c:Decision)->bool {
    let v=evidence(published(log,i));
    match v {
        Evidence::One(x)=>match crate::member::identity(x) {
            Some(Object::Local(id))=>{
                let k=t.form(x.ty);
                let xs=writes(log,Object::Local(id));
                if complete(t,k,xs) {
                    c.access==d.access && c.storage.absent==d.storage.absent && projected(t,k,xs,c.storage.present)
                } else {d==c}
            },
            _=>d==c,
        },
        _=>d==c,
    }
}
pub(super) open spec fn selection(log:Row,i:Slot,t:&TypeTable,n:Need,out:crate::types::Decision,kept:bool)->bool {
    &&& reachable(log,i,t) == !crate::law::blocked(reasons(log,t,Query::Layout),Node::Slot(i))
    &&& retains(log,i,t,out.storage.present)
    &&& precise(log,i,t,out.storage.present)
    &&& n matches Need::Wit(w) ==> out.access==crate::types::Access::Validate(w)
    &&& exists |s:Seq<Ty>,d:Decision,c:Decision|
        #[trigger] t.decided(s,n,d) && s.to_set()==alternatives(log,i,t) && #[trigger] proposal(log,i,t,d,c) &&
        kept==retains(log,i,t,c.storage.present) && out==if kept {c} else {t.general(n,c)}
}
pub(super) type Lay=spec_fn(Carrier<Storage>, TypeHandle)->bool;
#[verifier::prophetic]
pub(super) open spec fn layouts<E,F:FnMut(Carrier<Storage>)->Result<TypeHandle,E>>(f:F)->Lay {
    |s:Carrier<Storage>,h:TypeHandle| f.ensures((s,),Ok(h))
}
pub(super) closed spec fn connected(p:Row,i:Slot,t:&TypeTable,s:Storage,kept:bool)->bool {
    (evidence(published(p,i)) matches Evidence::One(Value{ty,origin:Provenance::Object(o)}) ==>
            (kept && complete(t,t.form(ty),writes(p,Object::Local(o))) ==> linked(p,t,s,Child{origin:o,ty})))
}
pub(super) open spec fn chooses(p:Row,i:Slot,t:&TypeTable,n:Need,lay:Lay,v:RegisterPlan,kept:bool)->bool {
    exists |d:Decision| #[trigger] selection(p,i,t,n,d,kept) &&
        v.site.access==d.access && lay(d.storage,v.site.storage) && v.site.simulates() &&
        connected(p,i,t,d.storage.present,kept) &&
        v.addressing.exact(t,d.storage)
}
spec fn listed(p:Row,t:&TypeTable,m:&Recipes,c:Child)->bool {
    let k=t.form(c.ty);
    let xs=writes(p,Object::Local(c.origin));
    let i=c.address();
    &&& (m@.contains_key(i) && m@[i] is Some)==complete(t,k,xs)
    &&& m@.contains_key(i) ==> (m@[i] matches Some(b) ==>
        projected(t,k,xs,Storage::Composite(b,None)) && recoverable(t,k,xs,Storage::Composite(b,None)))
}
spec fn catalog(p:Row,t:&TypeTable,m:&Recipes,len:int)->bool {
    &&& hash_map_inv(m)
    &&& forall |j:int| 0<=j<len ==> (#[trigger] p[j] matches Fact::Publish(_,Datum::Value(Value{ty,origin:Provenance::Object(origin)}))
        ==> listed(p,t,m,Child{ty,origin}))
    &&& forall |c:Child| #[trigger] m@.contains_key(c.address()) ==> listed(p,t,m,c)
}
spec fn linked(p:Row,t:&TypeTable,s:Storage,c:Child)->bool {
    s matches Storage::Composite(b,Some(a)) && a.root==c && catalog(p,t,&a.recipes,p.len() as int) &&
        a.recipes@.contains_key(c.address()) && a.recipes@[c.address()]==Some(b)
}
impl Resolved {
    spec fn represents(self,p:Row,t:&TypeTable,lay:Lay,id:crate::OriginId,s:Storage)->bool {
        let c=Carrier{present:s,absent:None};
        projected(t,t.form(self.ty),writes(p,Object::Local(id)),s) && linked(p,t,s,Child{origin:id,ty:self.ty}) &&
        lay(c,self.handle) && self.addressing.exact(t,c)
    }
    pub(super) closed spec fn approved(self,p:Row,t:&TypeTable,lay:Lay,id:crate::OriginId)->bool {
        complete(t,t.form(self.ty),writes(p,Object::Local(id))) &&
        exists |s:Storage| #[trigger] self.represents(p,t,lay,id,s)
    }
}
pub(super) open spec fn shared(m:&Handles,p:Row,t:&TypeTable,lay:Lay)->bool {
    hash_map_inv(m) && forall |id:crate::OriginId| #[trigger] m@.contains_key(id.0) ==> m@[id.0].approved(p,t,lay,id)
}
pub(super) open spec fn safe(log:Row,i:Slot,t:&TypeTable,storage:Storage)->bool {
    storage matches Storage::Fixed(s) ==> published(log,i).all(|a:Fact| valid_origin(log,a,t,s))
}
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
spec fn owner(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(i,_)=>Some(Node::Slot(i)),
        Fact::Site(w) if w.port is Write=>Some(Node::Object(w.object)),
        _=>None,
    }
}
spec fn ids(m:Posts,n:Node)->List {
    offsets(m,n.bucket())
}
spec fn policy(m:Posts,b:Seq<bool>,q:Query)->Policy {
    |n:Node| if ids(m,n).len()==0 { !(q is Escape) } else { b[ids(m,n)[0] as int] }
}
spec fn vertices(p:Row,m:Posts)->bool {
    forall |n:Node| {
        let v=#[trigger] ids(m,n);
        &&& v.len()>0 ==> v[0]<p.len() && owner(p[v[0] as int])==Some(n)
        &&& active(p,n)==(v.len()>0)
    }
}
proof fn partition(p:Row,m:Posts,t:&TypeTable)
    requires indexed(p,m,t)
    ensures vertices(p,m)
{
    reveal(indexed);
    assert forall |n:Node| {
        let v=#[trigger] ids(m,n);
        &&& v.len()>0 ==> v[0]<p.len() && owner(p[v[0] as int])==Some(n)
        &&& active(p,n)==(v.len()>0)
    } by {
        let key=n.bucket();
        let v=ids(m,n);
        assert(index(t,p,key,v));
        assert((|a:Fact|a.posts(t,key)) =~= (|a:Fact|owner(a)==Some(n)));
        if v.len()>0 { assert(v.contains(v[0])); }
    }
}
spec fn unchanged(p:Row,t:&TypeTable,k:int,m:Policy)->bool {
    0<=k<=p.len()<=usize::MAX && forall |j:int| #![trigger p[j]] #![trigger respects(p,t,j,Query::Changed(k as usize),m)] 0<=j<p.len() ==> respects(p,t,j,Query::Changed(k as usize),m)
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

proof fn same_row(p:Row,t:&TypeTable,k:int,m:Policy,x:Node,j:int)
    requires unchanged(p,t,k,m),m(x), k<=j<=p.len()
    ensures history(p.take(j),x)==history(p.take(k),x)
    decreases j
{
    if k<j {
        assert(respects(p,t,j-1,Query::Changed(k as usize),m));
        p.lemma_take_succ_push(j-1);
        same_row(p,t,k,m,x,j-1);
    }
}
proof fn stable_locations(p:Row,t:&TypeTable,k:int,m:Policy)
    requires unchanged(p,t,k,m)
    ensures
        forall |x:Node| m(x) ==> #[trigger] history(p,x)==history(p.take(k),x),
        forall |o:Object| m(Node::Object(o)) ==> #[trigger] writes(p,o)==writes(p.take(k),o),
        forall |x:Node| m(x) ==> #[trigger] active(p,x)==active(p.take(k),x),
        forall |o:Object,s:Aggregate| m(Node::Object(o)) ==> #[trigger] permits(p,o,t,s)==permits(p.take(k),o,t,s)
{
    let q=p.take(k);
    assert forall |x:Node| m(x) implies #[trigger] history(p,x)==history(q,x)
        by { same_row(p,t,k,m,x,p.len() as int); }
    assert forall |o:Object| m(Node::Object(o)) implies #[trigger] writes(p,o) =~= writes(q,o) by {
        let n=Node::Object(o);
        let xs=history(p,n);
        assert forall |i:int| 0<=i<xs.len() implies #[trigger] writes(p,o)[i]==writes(q,o)[i] by {
            p.lemma_filter_pred(|f:Fact|owner(f)==Some(n),i);
            p.lemma_filter_contains_rev(|f:Fact|owner(f)==Some(n),xs[i]);
            assert(respects(p,t,p.index_of(xs[i]),Query::Changed(k as usize),m));
            if let Fact::Site(w)=xs[i] { assert(published(p,w.at())==published(q,w.at())); }
        }
    }
}
proof fn steady(p:Row,t:&TypeTable,k:int,m:Policy,goal:Node,query:Query)
    requires unchanged(p,t,k,m), m(goal),!(query is Changed), query is Escape ==> active(p,goal)
    ensures feasible(p,t,query,goal)==feasible(p.take(k),t,query,goal),
        crate::law::blocked(reasons(p,t,query),goal)==crate::law::blocked(reasons(p.take(k),t,query),goal),
        feasible(p,t,query,goal)==!crate::law::blocked(reasons(p,t,query),goal)
{
    trace(p,t,query,goal);
    trace(p.take(k),t,query,goal);
    stable_locations(p,t,k,m);
    let q=p.take(k);
    let forward=feasible(q,t,query,goal);
    let a=if forward {q} else {p};
    let b=if forward {p} else {q};
    if feasible(a,t,query,goal) {
        let v=choose |v:Policy| coherent(a,t,query,v) && v(goal);
        let c=|x:Node| m(x) && v(x) && (query is Escape ==> active(p,x));
        assert forall |j:int| 0<=j<b.len() implies #[trigger] respects(b,t,j,query,c) by {
            assert(respects(p,t,j,Query::Changed(k as usize),m));
            if j<a.len(){assert(respects(a,t,j,query,v));}
            has_source(p,j);
            if let Fact::Publish(_,Datum::Value(x))=b[j] {
                if let Some(o)=crate::member::identity(x) {
                    if let Some(s)=t.form(x.ty).aggregate() {
                        let y=Node::Object(o);
                        if m(y) {
                            assert(permits(p,o,t,s)==permits(q,o,t,s));
                        }
                    }
                }
            }
        }
        assert(coherent(b,t,query,c));assert(feasible(b,t,query,goal));
    }
}
pub(super) open spec fn invalidates(q:Row,p:Row,t:&TypeTable,frames:usize,ready:ISet<Reader>)->bool {
    &&& forall |o:crate::OriginId| o.0.0<frames ==> #[trigger] ready.contains(Reader::Body(InstanceId(o.0.0))) ||
        lifetime(q,Object::Local(o),t)==lifetime(p,Object::Local(o),t)
    &&& forall |i:Slot| i.0.0<frames && i.0.1!=u32::MAX ==>
        #[trigger] ready.contains(Reader::Body(InstanceId(i.0.0))) || unchanged_slot(q,p,i,t)
}
pub(super) closed spec fn unchanged_slot(q:Row,p:Row,i:Slot,t:&TypeTable)->bool {
    &&& published(q,i)==published(p,i)
    &&& forall |s:Storage| #[trigger] retains(q,i,t,s)==retains(p,i,t,s)
    &&& forall |n:Need,d:Decision,b:bool| #[trigger] selection(q,i,t,n,d,b)==selection(p,i,t,n,d,b)
}
proof fn unchanged_choice(p:Row,t:&TypeTable,k:int,m:Policy,i:Slot)
    requires unchanged(p,t,k,m), m(Node::Slot(i))
    ensures unchanged_slot(p.take(k),p,i,t)
{
    let q=p.take(k);
    let x=Node::Slot(i);
    stable_locations(p,t,k,m);
    steady(p,t,k,m,x,Query::Layout);
    assert(reachable(p,i,t)==reachable(q,i,t));
    let xs=published(p,i);
    assert forall |j:int| 0<=j<xs.len() implies (dependency(#[trigger] xs[j]) matches Some(y) ==> m(y)) by {
        p.lemma_filter_pred(|a:Fact| owner(a)==Some(x),j);
        p.lemma_filter_contains_rev(|a:Fact| owner(a)==Some(x),xs[j]);
        assert(respects(p,t,p.index_of(xs[j]),Query::Changed(k as usize),m));
    }
    if xs.len()==1 && dependency(xs[0]) is Some {assert(m(dependency(xs[0]).unwrap()));}
    assert forall |s:Storage| #![trigger retains(p,i,t,s)] #![trigger retains(q,i,t,s)] retains(q,i,t,s)==retains(p,i,t,s) by {
        if let Storage::Fixed(shape)=s {
            assert forall |j:int| 0<=j<xs.len() implies #[trigger] valid_origin(p,xs[j],t,shape)==valid_origin(q,xs[j],t,shape) by {
                if let Some(y)=dependency(xs[j]) {assert(m(y));}
            }
        }
    }
    assert forall |d:Decision,c:Decision| #![trigger proposal(p,i,t,d,c)] #![trigger proposal(q,i,t,d,c)] proposal(q,i,t,d,c)==proposal(p,i,t,d,c) by {}
    assert forall |s:Storage| #[trigger] precise(q,i,t,s)==precise(p,i,t,s) by {}
    assert forall |n:Need,d:Decision,b:bool| #[trigger] selection(q,i,t,n,d,b)==selection(p,i,t,n,d,b) by {}
}
proof fn steady_lifetime(p:Row,t:&TypeTable,k:int,m:Policy,o:Object,returns:bool)
    requires unchanged(p,t,k,m),m(Node::Object(o))
    ensures local(p,o,t,returns)==local(p.take(k),o,t,returns)
{
    let x=Node::Object(o);
    stable_locations(p,t,k,m);
    if active(p,x) {steady(p,t,k,m,x,Query::Escape(returns));}
}
spec fn allowed(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,n:int,q:Query)->bool {
    b.len()==p.len() && forall |i:int| #![trigger p[i]] #![trigger respects(p,t,i,q,policy(m,b,q))] 0<=i<n ==> respects(p,t,i,q,policy(m,b,q))
}
spec fn maximal(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,q:Query)->bool {
    allowed(p,t,m,b,p.len() as int,q) && forall |c:Seq<bool>| #[trigger] allowed(p,t,m,c,p.len() as int,q) ==> crate::dependencies::subset(c,b)
}
proof fn reflects(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,q:Query,x:Node)
    requires vertices(p,m),maximal(p,t,m,b,q)
    ensures (!(q is Escape) || ids(m,x).len()!=0) ==> policy(m,b,q)(x)==feasible(p,t,q,x),
        feasible(p,t,q,x)==!crate::law::blocked(reasons(p,t,q),x)
{
    trace(p,t,q,x);
    let candidate=policy(m,b,q);
    assert(coherent(p,t,q,candidate));
    if candidate(x) {
        assert(exists |keep:Policy| #[trigger] coherent(p,t,q,keep) && keep(x));
    }
    if feasible(p,t,q,x) {
        let keep=choose |keep:Policy| coherent(p,t,q,keep) && keep(x);
        let c=p.map_values(|f:Fact| owner(f) matches Some(n) ==> keep(n));
        assert forall |j:int| 0<=j<p.len() implies #[trigger] respects(p,t,j,q,policy(m,c,q)) by {
            assert(respects(p,t,j,q,keep));
            has_source(p,j);
        }
        assert(allowed(p,t,m,c,p.len() as int,q));
        assert(crate::dependencies::subset(c,b));
        if ids(m,x).len()>0 {assert(policy(m,c,q)(x));assert(policy(m,b,q)(x));}
    }
}
impl Lifetimes {
    pub(super) closed spec fn valid(self,x:Index,t:&TypeTable)->bool {
        vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.confined@,Query::Escape(true))
            && maximal(x@,t,x.positions@,self.deferred@,Query::Escape(false))
    }
}
impl Checks {
    pub(super) closed spec fn solves(self,x:Index,t:&TypeTable,q:Query)->bool {
        vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.kept@,q)
    }
    pub(super) closed spec fn clean(self,x:Index,t:&TypeTable,k:usize,changed:List)->bool {
        crate::dependencies::complement(self.kept@,changed) &&
        self.solves(x,t,Query::Changed(k))
    }
    pub(super) closed spec fn current(self,x:Index,t:&TypeTable)->bool {
        self.exact(x@,t) && self.solves(x,t,Query::Layout) && catalog(x@,t,&self.recipes,x@.len() as int)
    }
    pub(super) closed spec fn exact(self,log:Row,t:&TypeTable)->bool {
        crate::root::current(&self.fields,t) && hash_map_inv(&self.known) && forall |o:Object| self.known@.contains_key(#[trigger] o.writers()) ==> {
            let (shape,ok)=self.known@[o.writers()];
            ok == permits(log,o,t,shape)
        }
    }
}
pub(super) open spec fn alternatives(log:Row,i:Slot,t:&TypeTable)->Set<Ty> {
    values(t,published(log,i))
}
impl Index {
    pub(super) closed spec fn same(self,y:Index)->bool { self@==y@ && self.positions@==y.positions@ }
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        self@.no_duplicates() && hash_map_inv(&self.positions) && indexed(self@,self.positions@,t)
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
    proof fn update(self,z:Self,a:Fact,mid:Posts,t:&TypeTable)
        requires self.valid(t),z@==self@.push(a),hash_map_inv(&z.positions),!self@.contains(a),
            appended(self.positions@,mid,a.lane(),self@.len() as usize),
            if a.key(t)==0 {mid==z.positions@} else {
                appended(mid,z.positions@,(a.lane().0,(a.lane().1+a.key(t)) as u64),self@.len() as usize)
            },self@.len()<usize::MAX,
        ensures z.valid(t)
    {
        broadcast use Seq::<_>::lemma_filter_push;
        reveal(indexed);
        assert forall |k:Bucket| index(t,z@,k,#[trigger] offsets(z.positions@,k)) by {
            let prev=offsets(self.positions@,k);
            let next=offsets(z.positions@,k);
            assert(index(t,self@,k,prev));
            assert(next == if a.posts(t,k) {prev.push(self@.len() as usize)} else {prev});
            let v=prev.map_values(|i:usize|self@[i as int]);
            assert(next.map_values(|i:usize|z@[i as int]) =~= if a.posts(t,k) {v.push(a)} else {v});
            assert forall |i:usize| i<z@.len() implies (#[trigger] next.contains(i) <==> z@[i as int].posts(t,k)) by {
                if prev.contains(i) { let j=choose |j:int| 0<=j<prev.len() && #[trigger] prev[j]==i; }
            }
        }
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
