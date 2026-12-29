use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::ordered;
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
type Policy=spec_fn(Node)->bool;
/// Publication and mutation create the two directions of the same ownership graph.
spec fn dependency(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(_,Datum::Value(v))=>match crate::member::identity(v) {Some(o)=>Some(Node::Object(o)),None=>None},
        Fact::Site(w) if w.port is Write=>Some(Node::Slot(w.at())),
        _=>None,
    }
}
spec fn exposed(n:Node)->bool {
    use crate::relation::Place;
    match n {
        Node::Object(o)=>o is Exposed,
        Node::Slot(i)=>{
            let env=InstanceId(i.0.0).env();
            i==env(Place::Result) || i==env(Place::Exception) || i==env(Place::Outside)
        },
    }
}
/// A caller-owned object can retain the stored value after the writer exits.
spec fn crosses(f:Fact)->bool {
    f matches Fact::Site(w) && w.port is Write && (w.object matches Object::Local(a) && a.0.0!=w.at().0.0)
}
spec fn active(p:Row,x:Node)->bool {
    exists |j:int| 0<=j<p.len() && owner(#[trigger] p[j])==Some(x)
}
spec fn conflict(p:Row,t:&TypeTable,f:Fact)->bool {
    f matches Fact::Publish(_,Datum::Value(v)) && (crate::member::identity(v) matches Some(o) &&
        (t.form(v.ty).aggregate() matches Some(s) && !permits(p,o,t,s)))
}
spec fn respects(p:Row,t:&TypeTable,k:int,q:Query,v:Policy)->bool {
    let a=p[k];
    owner(a) matches Some(x) ==> match q {
        Query::Escape=>{
            &&& exposed(x) ==> !v(x)
            &&& crosses(a) ==> !v(dependency(a).unwrap())
            &&& (dependency(a) matches Some(y) && v(y)) ==> v(x)
        },
        Query::Layout=>{
            &&& v(x) ==> (dependency(a) matches Some(y) ==> v(y))
            &&& conflict(p,t,a) ==> !v(dependency(a).unwrap())
        },
        Query::Changed(j)=>{
            &&& v(x) ==> k<j
            &&& dependency(a) matches Some(y) ==> (v(x) ==> v(y)) && (active(p,y) && v(y) ==> v(x))
        },
    }
}
spec fn written(p:Row,o:Object)->bool {
    exists |w:Access| #[trigger] p.contains(Fact::Site(w)) && w.port is Write && w.object==o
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
    |x:Node,y:Option<Node>| exists |k:int| 0<=k<p.len() && {
        let f=#[trigger] p[k];
        if q is Escape {
            match y {
                Some(_)=>owner(f)==y && dependency(f)==Some(x),
                None=>(owner(f)==Some(x) && exposed(x)) || (crosses(f) && dependency(f)==Some(x)),
            }
        } else {
            match y {
                Some(_)=>owner(f)==Some(x) && dependency(f)==y,
                None=>dependency(f)==Some(x) && conflict(p,t,f),
            }
        }
    }
}
pub(super) closed spec fn local(p:Row,o:Object,t:&TypeTable)->bool {
    written(p,o) && !crate::law::blocked(reasons(p,t,Query::Escape),Node::Object(o))
}
proof fn trace(p:Row,t:&TypeTable,q:Query,x:Node)
    requires !(q is Changed)
    ensures feasible(p,t,q,x) == !crate::law::blocked(reasons(p,t,q),x)
{
    use crate::law::*;
    reveal(reasons);
    let r=reasons(p,t,q);
    assert forall |m:Policy| #![trigger coherent(p,t,q,m)] #![trigger stable(r,m)] coherent(p,t,q,m) <==> stable(r,m) by {
        if stable(r,m) {
            assert forall |k:int| 0<=k<p.len() implies #[trigger] respects(p,t,k,q,m) by {
                if let Some(a)=crate::index::owner(p[k]) {
                    assert(r(a,None) ==> !m(a));
                    if let Some(b)=dependency(p[k]) {
                        assert(if q is Escape { r(b,Some(a)) } else {r(a,Some(b))});
                        assert(r(b,None) ==> !m(b));
                    }
                }
            }
        }
    }
    obstruction(r,x);
    assert(survives(r,x)==feasible(p,t,q,x));
}
spec fn complete(p:Row,t:&TypeTable,k:TyKind,xs:Row)->bool {
    &&& k is RecordLiteral || k is ListLiteral
    &&& xs.all(|a:Fact|plain(p,t,k,a))
    &&& forall |n| #[trigger] initializes(t,k,Some(n)) ==> xs.any(|a:Fact|writes_cell(a,Some(n)))
}
impl Initial {
    spec fn accumulated(self,p:Row,t:&TypeTable,k:TyKind,xs:Row)->bool {
        &&& xs.all(|a:Fact|plain(p,t,k,a))
        &&& match self {
            Initial::List(v)=>k is ListLiteral && ordered(v@) && v@.to_set().to_iset()==terms(p,t,xs,None),
            Initial::Record(r)=>k is RecordLiteral && r.valid() && forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(p,t,xs,Some(n)),
        }
    }
}
proof fn append_terms(p:Row,t:&TypeTable,xs:Row,w:Access,cell:Option<crate::NameId>)
    requires writes_cell(Fact::Site(w),cell)
    ensures forall |n| #[trigger] terms(p,t,xs.push(Fact::Site(w)),n) ==
        if cell==n {terms(p,t,xs,n).union(alternatives(p,w.at(),t).to_iset())} else {terms(p,t,xs,n)}
{
    let a=Fact::Site(w);
    assert forall |n| #[trigger] terms(p,t,xs.push(a),n) ==
        if cell==n {terms(p,t,xs,n).union(alternatives(p,w.at(),t).to_iset())} else {terms(p,t,xs,n)} by {
        assert forall |v| #[trigger] terms(p,t,xs.push(a),n).contains(v) ==
            (terms(p,t,xs,n).contains(v) || (cell==n && alternatives(p,w.at(),t).contains(v))) by {
            crate::law::extend(xs,a,|f:Fact| f matches Fact::Site(u) && writes_cell(f,n) && alternatives(p,u.at(),t).contains(v));
        }
    }
}
proof fn inhabited(p:Row,t:&TypeTable,k:TyKind,xs:Row,n:crate::NameId)
    requires xs.all(|a:Fact|plain(p,t,k,a))
    ensures xs.any(|a:Fact|writes_cell(a,Some(n)))==(terms(p,t,xs,Some(n))!=ISet::<Ty>::empty())
{
    if xs.any(|a:Fact|writes_cell(a,Some(n))) {
        let j=choose |j:int| 0<=j<xs.len() && writes_cell(xs[j],Some(n));
        let ys=match xs[j] { Fact::Site(w)=>alternatives(p,w.at(),t),_=>Set::empty() };
        vstd::set_lib::lemma_set_empty_equivalency_len(ys);
        let y=choose |y| ys.contains(y);
        let f=|a:Fact| a matches Fact::Site(w) && writes_cell(a,Some(n)) && alternatives(p,w.at(),t).contains(y);
        assert(f(xs[j]));
        assert(xs.any(f));
        assert(terms(p,t,xs,Some(n)).contains(y));
    } else {
        assert forall |y| !#[trigger] terms(p,t,xs,Some(n)).contains(y) by {
            let f=|a:Fact| a matches Fact::Site(w) && writes_cell(a,Some(n)) && alternatives(p,w.at(),t).contains(y);
            if xs.any(f) {
                let j=choose |j:int| 0<=j<xs.len() && f(xs[j]);
                assert((|a:Fact|writes_cell(a,Some(n)))(xs[j]));
            }
        }
        assert(terms(p,t,xs,Some(n)) =~= ISet::<Ty>::empty());
    }
}
spec fn writers(p:Row,o:Object)->Row {
    p.filter(|f:Fact| f matches Fact::Site(w) && w.port is Write && w.object==o)
}
spec fn initializes(t:&TypeTable,k:crate::TyKind,n:Option<crate::NameId>)->bool {
    match k {
        crate::TyKind::ListLiteral=>n is None,
        crate::TyKind::RecordLiteral(r)=>n matches Some(name) && t.data.props(r).any(|f:crate::ObjectProp|f.name==name),
        _=>false,
    }
}
spec fn writes_cell(a:Fact,n:Option<crate::NameId>)->bool {
    a matches Fact::Site(w) && match w.property {
        Selector::Member(Part::Data,Property::Field(name))=>n==Some(name),
        Selector::Member(Part::Data,Property::Item(_) | Property::Element)=>n is None,
        _=>false,
    }
}
spec fn all_data(xs:Row)->bool {
    xs.all(|a:Fact| a matches Fact::Publish(_,Datum::Value(v)) && v.origin !is Missing)
}
spec fn data(p:Row,i:Slot)->bool {
    published(p,i).all(|a:Fact| a matches Fact::Publish(_,Datum::Value(v)) && v.origin !is Missing)
}
spec fn plain(p:Row,t:&TypeTable,k:crate::TyKind,a:Fact)->bool {
    &&& exists |n| #[trigger] writes_cell(a,n) && initializes(t,k,n)
    &&& a matches Fact::Site(w) && data(p,w.at()) && alternatives(p,w.at(),t).len()>0
}
spec fn terms(p:Row,t:&TypeTable,xs:Row,n:Option<crate::NameId>)->ISet<Ty> {
    ISet::new(|v:Ty| xs.any(|a:Fact| a matches Fact::Site(w) && writes_cell(a,n) && alternatives(p,w.at(),t).contains(v)))
}
spec fn projected(p:Row,t:&TypeTable,k:crate::TyKind,xs:Row,s:Storage)->bool {
    s matches Storage::Composite(b) && match *b {
        crate::choice::Body::List(v)=>k is ListLiteral && v@.to_set().to_iset()==terms(p,t,xs,None),
        crate::choice::Body::Values(tags,r)=> {
            &&& k is RecordLiteral && tags@.len()==0
            &&& r.exact(|n|initializes(t,k,Some(n)),|n|terms(p,t,xs,Some(n)))
        },
        _=>false,
    }
}
pub(super) closed spec fn precise(p:Row,i:Slot,t:&TypeTable,s:Storage)->bool {
    evidence(published(p,i)) matches Evidence::One(v) ==> (crate::member::identity(v) matches Some(Object::Local(id)) ==> {
        let k=t.form(v.ty);
        let xs=writers(p,Object::Local(id));
        (k is RecordLiteral || k is ListLiteral) && reachable(p,i,t) && xs.all(|a:Fact|plain(p,t,k,a)) &&
        (forall |n| #[trigger] initializes(t,k,Some(n)) ==> xs.any(|a:Fact|writes_cell(a,Some(n))))
        ==> projected(p,t,k,xs,s)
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
                let xs=writers(log,Object::Local(id));
                if complete(log,t,k,xs) {
                    c.access==d.access && c.storage.absent==d.storage.absent && projected(log,t,k,xs,c.storage.present)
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
pub(super) open spec fn safe(log:Row,i:Slot,t:&TypeTable,storage:Storage)->bool {
    storage matches Storage::Fixed(shape) ==> (
    forall |v:Value,w:Access| #[trigger] published(log,i).contains(Fact::Publish(i,Datum::Value(v)))
        && #[trigger] log.contains(Fact::Site(w)) && w.port is Write && crate::member::identity(v)==Some(w.object)
        ==> covers_write(log,t,shape,w))
}
pub(super) open spec fn published(log:Row,i:Slot)->Row {
    log.filter(|f:Fact|f matches Fact::Publish(j,_) && j==i)
}
spec fn valid_origin(log:Row,a:Fact,t:&TypeTable,shape:Aggregate)->bool {
    a matches Fact::Publish(_,Datum::Value(v)) ==> (crate::member::identity(v) matches Some(o) ==>
        permits(log,o,t,shape))
}
#[verifier::opaque]
pub(super) open spec fn covers_write(log:Row,t:&TypeTable,shape:Aggregate,w:Access)->bool {
    use crate::property::{Selector,Part,Property};
    fits(t,shape,w.property,alternatives(log,w.at(),t))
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
    forall |w:Access| #[trigger] log.contains(Fact::Site(w)) && w.port is Write && w.object==o ==> covers_write(log,t,shape,w)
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
        &&& forall |j:int| 0<=j<p.len() && owner(#[trigger] p[j])==Some(n) ==> v.len()>0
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
        &&& forall |j:int| 0<=j<p.len() && owner(#[trigger] p[j])==Some(n) ==> v.len()>0
    } by {
        let key=n.bucket();
        let v=ids(m,n);
        assert(index(t,p,key,v));
        if v.len()>0 { assert(v.contains(v[0])); }
        assert forall |j:int| 0<=j<p.len() && owner(#[trigger] p[j])==Some(n) implies v.len()>0 by {
            assert(v.contains(j as usize));
        }
    }
}
spec fn unchanged(p:Row,t:&TypeTable,k:int,m:Policy)->bool {
    0<=k<=p.len()<=usize::MAX && forall |j:int| #![trigger p[j]] #![trigger respects(p,t,j,Query::Changed(k as usize),m)] 0<=j<p.len() ==> respects(p,t,j,Query::Changed(k as usize),m)
}
proof fn same_row(p:Row,t:&TypeTable,k:int,m:Policy,i:Slot,j:int)
    requires unchanged(p,t,k,m),m(Node::Slot(i)), k<=j<=p.len()
    ensures published(p.take(j),i)==published(p.take(k),i)
    decreases j
{
    if k<j {
        assert(respects(p,t,j-1,Query::Changed(k as usize),m));
        p.lemma_take_succ_push(j-1);
        same_row(p,t,k,m,i,j-1);
    }
}
proof fn stable_locations(p:Row,t:&TypeTable,k:int,m:Policy)
    requires unchanged(p,t,k,m)
    ensures
        forall |i:Slot| m(Node::Slot(i)) ==> #[trigger] published(p,i)==published(p.take(k),i),
        forall |o:Object,s:Aggregate| m(Node::Object(o)) ==> #[trigger] permits(p,o,t,s)==permits(p.take(k),o,t,s)
{
    reveal(covers_write);
    let q=p.take(k);
    assert forall |i:Slot| m(Node::Slot(i)) implies #[trigger] published(p,i)==published(q,i)
        by { same_row(p,t,k,m,i,p.len() as int); }
    assert forall |w:Access| #![trigger p.contains(Fact::Site(w))] #![trigger q.contains(Fact::Site(w))] w.port is Write && m(Node::Object(w.object)) implies {
        &&& p.contains(Fact::Site(w))==q.contains(Fact::Site(w))
        &&& p.contains(Fact::Site(w)) ==> m(Node::Slot(w.at()))
    } by {
        if q.contains(Fact::Site(w)) {
            let j=q.index_of(Fact::Site(w)); assert(p[j]==Fact::Site(w));
        }
        if p.contains(Fact::Site(w)) {
            let j=p.index_of(Fact::Site(w)); assert(respects(p,t,j,Query::Changed(k as usize),m));
            assert(q[j]==Fact::Site(w));
        }
    }
    assert forall |o:Object,s:Aggregate| m(Node::Object(o))
        implies #[trigger] permits(p,o,t,s)==permits(q,o,t,s) by {
        assert forall |w:Access| w.object==o && w.port is Write && #[trigger] p.contains(Fact::Site(w))
            implies covers_write(p,t,s,w)==covers_write(q,t,s,w)
            by { assert(published(p,w.at())==published(q,w.at())); }
    }
}
proof fn steady(p:Row,t:&TypeTable,k:int,m:Policy,goal:Node,query:Query)
    requires unchanged(p,t,k,m), m(goal),!(query is Changed), query is Escape ==> active(p,goal)
    ensures feasible(p,t,query,goal)==feasible(p.take(k),t,query,goal)
{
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
            if let Some(x)=owner(p[j]) {assert(active(p,x));}
            if let Fact::Publish(_,Datum::Value(x))=b[j] {
                if let Some(o)=crate::member::identity(x) {
                    if let Some(s)=t.form(x.ty).aggregate() {
                        let y=Node::Object(o);
                        if m(y) {
                            if active(p,y) { assert(permits(p,o,t,s)==permits(q,o,t,s)); }
                            else { inactive(p,k,o,t,s); }
                        }
                    }
                }
            }
        }
        assert(coherent(b,t,query,c));assert(feasible(b,t,query,goal));
    }
}
proof fn inactive(p:Row,k:int,o:Object,t:&TypeTable,s:Aggregate)
    requires 0<=k<=p.len(),!active(p,Node::Object(o))
    ensures permits(p,o,t,s),permits(p.take(k),o,t,s)
{
    let q=p.take(k);
    assert forall |w:Access| #![trigger p.contains(Fact::Site(w))] #![trigger q.contains(Fact::Site(w))]
        w.port is Write && w.object==o && (p.contains(Fact::Site(w)) || q.contains(Fact::Site(w))) implies false by {
        let j=if p.contains(Fact::Site(w)) {p.index_of(Fact::Site(w))} else {q.index_of(Fact::Site(w))};
        assert(owner(p[j])==Some(Node::Object(o)));
        assert(active(p,Node::Object(o)));
    }
}
proof fn unchanged_choice(p:Row,t:&TypeTable,k:int,m:Policy,i:Slot)
    requires unchanged(p,t,k,m), m(Node::Slot(i))
    ensures forall |s:Storage| #[trigger] retains(p.take(k),i,t,s)==retains(p,i,t,s)
{
    stable_locations(p,t,k,m);
    let q=p.take(k);
    steady(p,t,k,m,Node::Slot(i),Query::Layout);
    assert(reachable(p,i,t)==reachable(q,i,t));
    assert forall |s:Storage| #[trigger] retains(q,i,t,s)==retains(p,i,t,s) by {
        if let Storage::Fixed(shape)=s {
            assert forall |v:Value| #[trigger] published(p,i).contains(Fact::Publish(i,Datum::Value(v)))
                implies (crate::member::identity(v) matches Some(o) ==> m(Node::Object(o)) && permits(p,o,t,shape)==permits(q,o,t,shape)) by {
                let f=Fact::Publish(i,Datum::Value(v));
                p.lemma_filter_contains_rev(|x:Fact| x matches Fact::Publish(j,_) && j==i,f);
                let j=p.index_of(f);
                assert(respects(p,t,j,Query::Changed(k as usize),m));
            }
        }
    }
}
proof fn steady_lifetime(p:Row,t:&TypeTable,k:int,m:Policy,o:Object)
    requires unchanged(p,t,k,m),m(Node::Object(o))
    ensures local(p,o,t)==local(p.take(k),o,t)
{
    let q=p.take(k);
    let x=Node::Object(o);
    trace(p,t,Query::Escape,x);
    trace(q,t,Query::Escape,x);
    assert forall |w:Access| #![trigger p.contains(Fact::Site(w))] #![trigger q.contains(Fact::Site(w))] w.port is Write && w.object==o
        implies p.contains(Fact::Site(w))==q.contains(Fact::Site(w)) && (p.contains(Fact::Site(w)) ==> active(p,x)) by {
        let a=Fact::Site(w);
        if p.contains(a) {
            let j=p.index_of(a);
            assert(respects(p,t,j,Query::Changed(k as usize),m));
            assert(owner(p[j])==Some(x));
            assert(q[j]==a);
        }
        if q.contains(a) {assert(p[q.index_of(a)]==a);}
    }
    if written(p,o) { assert(active(p,x)); steady(p,t,k,m,x,Query::Escape); }
}
spec fn allowed(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,n:int,q:Query)->bool {
    b.len()==p.len() && forall |i:int| #![trigger p[i]] #![trigger respects(p,t,i,q,policy(m,b,q))] 0<=i<n ==> respects(p,t,i,q,policy(m,b,q))
}
spec fn maximal(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,q:Query)->bool {
    allowed(p,t,m,b,p.len() as int,q) && forall |c:Seq<bool>| #[trigger] allowed(p,t,m,c,p.len() as int,q) ==> crate::dependencies::subset(c,b)
}
proof fn reflects(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,q:Query,x:Node)
    requires vertices(p,m),maximal(p,t,m,b,q)
    ensures (!(q is Escape) || ids(m,x).len()!=0) ==> policy(m,b,q)(x)==feasible(p,t,q,x)
{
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
            if let Fact::Publish(_,Datum::Value(v))=p[j] {
                if let Some(o)=crate::member::identity(v) {
                    if ids(m,Node::Object(o)).len()==0 {
                        unwritten(p,t,m,o);
                    }
                }
            }
        }
        assert(allowed(p,t,m,c,p.len() as int,q));
        assert(crate::dependencies::subset(c,b));
        if ids(m,x).len()>0 {assert(policy(m,c,q)(x));assert(policy(m,b,q)(x));}
    }
}
proof fn unwritten(p:Row,t:&TypeTable,m:Posts,o:Object)
    requires vertices(p,m)
    ensures written(p,o)==(ids(m,Node::Object(o)).len()!=0), !written(p,o) ==> (forall |s:Aggregate| #[trigger] permits(p,o,t,s))
{
    if ids(m,Node::Object(o)).len()!=0 {
        let j=ids(m,Node::Object(o))[0] as int;
        assert(owner(p[j])==Some(Node::Object(o)));
        assert(p.contains(p[j]));assert(written(p,o));
        return;
    }
    assert forall |w:Access| #[trigger] p.contains(Fact::Site(w)) && w.port is Write && w.object==o implies false by {
        let k=p.index_of(Fact::Site(w));
        assert(owner(p[k])==Some(Node::Object(o)));
    }
}
impl Checks {
    pub(super) closed spec fn lifetimes(self,x:Index,t:&TypeTable)->bool {
        vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.kept@,Query::Escape)
    }
    pub(super) closed spec fn clean(self,x:Index,t:&TypeTable,k:usize,changed:List)->bool {
        crate::dependencies::complement(self.kept@,changed) &&
        vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.kept@,Query::Changed(k))
    }
    pub(super) closed spec fn current(self,x:Index,t:&TypeTable)->bool {
        self.exact(x@,t) && vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.kept@,Query::Layout)
    }
    pub(super) closed spec fn exact(self,log:Row,t:&TypeTable)->bool {
        hash_map_inv(&self.known) && forall |o:Object| self.known@.contains_key(#[trigger] o.writers()) ==> {
            let (shape,ok)=self.known@[o.writers()];
            ok == permits(log,o,t,shape)
        }
    }
}
pub(super) open spec fn alternatives(log:Row,i:Slot,t:&TypeTable)->Set<Ty> {
    t.data.flatten(published(log,i).map_values(|f:Fact|arm(f)))
}
impl Index {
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
