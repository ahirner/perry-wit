use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::ordered;
use crate::fact::{fires,interaction,image,covers,transition,Facts,facts};
broadcast use {crate::unions::flattening,vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push,Seq::<_>::lemma_take_len};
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
        let x=p[j];
        let y=p[i];
        let m=matching(t,emit);
        (crate::law::owner(p,start,k,m,x,y)) ==
            (k==j && (if emit {fires(t,y,x)} else {y.candidate(t,x)}) && j>=start)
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
        if p.take(start).contains(p[j]) { let n=p.take(start).index_of(p[j]); }
        if j<start {assert(p.take(start)[j]==p[j]);assert(p.take(start)[i]==p[i]);}
        assert forall |f:Fact| #![trigger interaction(t,p[i],p[j],f)] #![trigger interaction(t,p[j],p[i],f)] interaction(t,p[i],p[j],f)==interaction(t,p[j],p[i],f) by {}
    }
}
pub(super) open spec fn partners(p:Row,a:Fact,t:&TypeTable)->Row {
    crate::law::row(p,a,matching(t,false))
}
pub(super) open spec fn deliveries(p:Row,a:Fact,t:&TypeTable)->nat {
    crate::law::row(p,a,matching(t,true)).len()+unary(a)
}
proof fn filtered(p:Row,t:&TypeTable,a:Fact)
    requires !p.contains(a)
    ensures ({
        let out=partners(p,a,t);
        &&& deliveries(p,a,t)==deliveries(out,a,t)<=out.len()+unary(a)
        &&& forall |z:Facts| #[trigger] covers(t,a,facts(out),z) <==> covers(t,a,facts(p),z)
    })
    decreases p.len()
{
    if p.len()==0 { reveal(Seq::filter); } else {
        let v=p.drop_last();
        let b=p.last();
        assert(v.push(b) =~= p);
        filtered(v,t,a);
        let x=partners(v,a,t);
        if fires(t,a,b) {
            let f=choose |f:Fact|interaction(t,a,b,f);
            a.covers(b,t,f);
        }
        assert(partners(p,a,t)==if a.candidate(t,b){x.push(b)} else {x});
        assert forall |z:Facts| #[trigger] covers(t,a,facts(partners(p,a,t)),z) <==> covers(t,a,facts(p),z)
            by {assert(covers(t,a,facts(x),z)==covers(t,a,facts(v),z));}
    }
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
pub(super) enum Node { Slot(Slot), Object(Object) }
type Policy=spec_fn(Node)->bool;
spec fn intrinsic(t:&TypeTable,x:Ty)->Option<Aggregate> {
    use crate::TyKind::*;
    match t.form(x) {
        Array(y)=>Some(Aggregate::Array(y)),
        Tuple(r)=>Some(Aggregate::Tuple(r)),
        Object{props,index:None}=>Some(Aggregate::Record(props)),
        _=>None,
    }
}
spec fn respects(p:Row,t:&TypeTable,f:Fact,keep:Policy)->bool {
    match f {
        Fact::Publish(i,Datum::Value(v))=>crate::member::identity(v) matches Some(o) ==> {
            &&& keep(Node::Slot(i)) ==> keep(Node::Object(o))
            &&& keep(Node::Object(o)) ==> (intrinsic(t,v.ty) matches Some(s) ==> permits(p,o,t,s))
        },
        Fact::Site(w)=>w.port is Write && keep(Node::Object(w.object)) ==> keep(Node::Slot(w.at())),
        _=>true,
    }
}
spec fn coherent(p:Row,t:&TypeTable,keep:Policy)->bool {
    forall |i:int| 0<=i<p.len() ==> respects(p,t,#[trigger] p[i],keep)
}
pub(super) closed spec fn reachable(p:Row,i:Slot,t:&TypeTable)->bool {
    exists |keep:Policy| #[trigger] coherent(p,t,keep) && keep(Node::Slot(i))
}
#[verifier::opaque]
pub(super) closed spec fn reasons(p:Row,t:&TypeTable)->crate::law::Rule<Node> {
    |x:Node,y:Option<Node>| exists |k:int| 0<=k<p.len() && match (#[trigger] p[k]) {
        Fact::Publish(i,Datum::Value(v))=>crate::member::identity(v) matches Some(o) && (
            (x==Node::Slot(i) && y==Some(Node::Object(o))) ||
            (x==Node::Object(o) && y is None &&
               (intrinsic(t,v.ty) matches Some(s) && !permits(p,o,t,s)))),
        Fact::Site(w)=>w.port is Write && x==Node::Object(w.object) && y==Some(Node::Slot(w.at())),
        _=>false,
    }
}
proof fn trace(p:Row,t:&TypeTable,i:Slot)
    ensures reachable(p,i,t) == !crate::law::blocked(reasons(p,t),Node::Slot(i))
{
    use crate::law::*;
    reveal(reasons);
    let r=reasons(p,t);
    assert forall |m:Policy| #![trigger coherent(p,t,m)] #![trigger stable(r,m)] coherent(p,t,m) <==> stable(r,m) by {
        if stable(r,m) {
            assert forall |k:int| 0<=k<p.len() implies respects(p,t,#[trigger] p[k],m) by {
                match p[k] {
                    Fact::Publish(j,Datum::Value(v))=>if let Some(o)=crate::member::identity(v) {
                        assert(r(Node::Slot(j),Some(Node::Object(o))));
                        assert(!r(Node::Object(o),None) || !m(Node::Object(o)));
                    },
                    Fact::Site(w)=>if w.port is Write {
                        assert(r(Node::Object(w.object),Some(Node::Slot(w.at()))));
                    },
                    _=>{},
                }
            }
        }
        if coherent(p,t,m) {
            assert forall |x:Node,y:Option<Node>| #[trigger] r(x,y) && m(x)
                implies (y matches Some(z) && m(z)) by {}
        }
    }
    obstruction(r,Node::Slot(i));
    assert(survives(r,Node::Slot(i))==reachable(p,i,t));
}
pub(super) open spec fn retains(p:Row,i:Slot,t:&TypeTable,s:Storage)->bool {
    safe(p,i,t,s) && (s is Fixed || s is Composite ==> reachable(p,i,t))
}
pub(super) open spec fn selection(log:Row,i:Slot,t:&TypeTable,n:Need,free:Seq<bool>,out:crate::types::Decision,kept:bool)->bool {
    &&& reachable(log,i,t) == !crate::law::blocked(reasons(log,t),Node::Slot(i))
    &&& retains(log,i,t,out.storage.present)
    &&& exists |s:Seq<Ty>,d:crate::types::Decision|
        #[trigger] t.decided(s,n,free,d) && s.to_set()==alternatives(log,i,t) &&
        kept==retains(log,i,t,d.storage.present) && out==if kept {d} else {t.general(n,d)}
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
    offsets(m,match n {Node::Slot(i)=>(i.0,0),Node::Object(o)=>o.writers()})
}
spec fn policy(m:Posts,b:Seq<bool>)->Policy {
    |n:Node| ids(m,n).len()==0 || b[ids(m,n)[0] as int]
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
        let key=match n {Node::Slot(i)=>(i.0,0u64),Node::Object(o)=>o.writers()};
        let v=ids(m,n);
        assert(index(t,p,key,v));
        if v.len()>0 { assert(v.contains(v[0])); }
        assert forall |j:int| 0<=j<p.len() && owner(#[trigger] p[j])==Some(n) implies v.len()>0 by {
            assert(v.contains(j as usize));
        }
    }
}
/// In a quiet region, publications, writes and their sources are unchanged.
/// A new reference outside the region can add a constraint on an existing object.
spec fn quiet(p:Row,t:&TypeTable,k:int,j:int,m:Policy)->bool {
    match p[j] {
        Fact::Publish(i,d) => {
            &&& m(Node::Slot(i)) ==> j<k
            &&& d matches Datum::Value(v) ==> (crate::member::identity(v) matches Some(o) ==> {
                &&& m(Node::Slot(i)) ==> m(Node::Object(o))
                &&& j>=k && m(Node::Object(o)) ==> (intrinsic(t,v.ty) matches Some(s) ==> permits(p,o,t,s))
            })
        },
        Fact::Site(w)=>w.port is Write && m(Node::Object(w.object)) ==> j<k && m(Node::Slot(w.at())),
        _=>true,
    }
}
spec fn unchanged(p:Row,t:&TypeTable,k:int,m:Policy)->bool {
    0<=k<=p.len() && forall |j:int| 0<=j<p.len() ==> #[trigger] quiet(p,t,k,j,m)
}
proof fn same_row(p:Row,t:&TypeTable,k:int,m:Policy,i:Slot,j:int)
    requires unchanged(p,t,k,m),m(Node::Slot(i)), k<=j<=p.len()
    ensures published(p.take(j),i)==published(p.take(k),i)
    decreases j
{
    if k<j {
        assert(quiet(p,t,k,j-1,m));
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
            let j=p.index_of(Fact::Site(w)); assert(quiet(p,t,k,j,m));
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
proof fn unchanged_choice(p:Row,t:&TypeTable,k:int,m:Policy,i:Slot)
    requires unchanged(p,t,k,m), m(Node::Slot(i))
    ensures forall |s:Storage| #[trigger] retains(p.take(k),i,t,s)==retains(p,i,t,s)
{
    stable_locations(p,t,k,m);
    let q=p.take(k);
    let forward=reachable(q,i,t);
    let a=if forward {q} else {p};
    let b=if forward {p} else {q};
    if reachable(a,i,t) {
        let v=choose |v:Policy| coherent(a,t,v) && v(Node::Slot(i));
        let c=|x:Node| m(x) && v(x);
        assert forall |j:int| 0<=j<b.len() implies respects(b,t,#[trigger] b[j],c) by {
            assert(quiet(p,t,k,j,m));
            if j<a.len(){assert(respects(a,t,a[j],v));}
            if let Fact::Publish(_,Datum::Value(x))=b[j] {
                if let Some(o)=crate::member::identity(x) {
                    if let Some(s)=intrinsic(t,x.ty) {
                        if m(Node::Object(o)) {assert(permits(p,o,t,s)==permits(q,o,t,s));}
                    }
                }
            }
        }
        assert(coherent(b,t,c));assert(reachable(b,i,t));
    }
    assert(reachable(p,i,t)==reachable(q,i,t));
    assert forall |s:Storage| #[trigger] retains(q,i,t,s)==retains(p,i,t,s) by {
        if let Storage::Fixed(shape)=s {
            assert forall |v:Value| #[trigger] published(p,i).contains(Fact::Publish(i,Datum::Value(v)))
                implies (crate::member::identity(v) matches Some(o) ==> m(Node::Object(o)) && permits(p,o,t,shape)==permits(q,o,t,shape)) by {
                let f=Fact::Publish(i,Datum::Value(v));
                p.lemma_filter_contains_rev(|x:Fact| x matches Fact::Publish(j,_) && j==i,f);
                let j=p.index_of(f);
                assert(quiet(p,t,k,j,m));
            }
        }
    }
}
spec fn allowed(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,n:int,since:Option<usize>)->bool {
    let v=policy(m,b);
    b.len()==p.len() && forall |i:int| 0<=i<n ==> match since {
        Some(k)=>quiet(p,t,k as int,i,v) && (p[i] matches Fact::Publish(_,Datum::Value(x))
            ==> (crate::member::identity(x) matches Some(o) ==> i<k || ids(m,Node::Object(o)).len()==0 || !v(Node::Object(o)))),
        None=>respects(p,t,#[trigger] p[i],v),
    }
}
spec fn maximal(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,since:Option<usize>)->bool {
    allowed(p,t,m,b,p.len() as int,since) && forall |c:Seq<bool>| #[trigger] allowed(p,t,m,c,p.len() as int,since) ==> crate::dependencies::subset(c,b)
}
proof fn reflects(p:Row,t:&TypeTable,m:Posts,b:Seq<bool>,i:Slot)
    requires vertices(p,m),maximal(p,t,m,b,None)
    ensures policy(m,b)(Node::Slot(i))==reachable(p,i,t)
{
    let candidate=policy(m,b);
    assert(coherent(p,t,candidate));
    if candidate(Node::Slot(i)) {
        assert(exists |keep:Policy| #[trigger] coherent(p,t,keep) && keep(Node::Slot(i)));
    }
    if reachable(p,i,t) {
        let keep=choose |keep:Policy| coherent(p,t,keep) && keep(Node::Slot(i));
        let c=p.map_values(|f:Fact| owner(f) matches Some(n) ==> keep(n));
        assert forall |j:int| 0<=j<p.len() implies respects(p,t,#[trigger] p[j],policy(m,c)) by {
            assert(respects(p,t,p[j],keep));
            if let Fact::Publish(_,Datum::Value(v))=p[j] {
                if let Some(o)=crate::member::identity(v) {
                    if ids(m,Node::Object(o)).len()==0 {
                        unwritten(p,t,m,o);
                    }
                }
            }
        }
        assert(allowed(p,t,m,c,p.len() as int,None));
        assert(crate::dependencies::subset(c,b));
        assert(policy(m,c)(Node::Slot(i)));
        assert(policy(m,b)(Node::Slot(i)));
    }
}
proof fn unwritten(p:Row,t:&TypeTable,m:Posts,o:Object)
    requires vertices(p,m),ids(m,Node::Object(o)).len()==0
    ensures forall |s:Aggregate| #[trigger] permits(p,o,t,s)
{
    assert forall |w:Access| #[trigger] p.contains(Fact::Site(w)) && w.port is Write && w.object==o implies false by {
        let k=p.index_of(Fact::Site(w));
        assert(owner(p[k])==Some(Node::Object(o)));
    }
}
impl Checks {
    pub(super) closed spec fn clean(self,x:Index,t:&TypeTable,k:usize,changed:List)->bool {
        crate::dependencies::complement(self.kept@,changed) &&
        vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.kept@,Some(k))
    }
    pub(super) closed spec fn current(self,x:Index,t:&TypeTable)->bool {
        self.exact(x@,t) && vertices(x@,x.positions@) && maximal(x@,t,x.positions@,self.kept@,None)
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

proof fn gap(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List,i:int,j:int,lo:int,hi:int)
    requires selected(p,accept,x,y),0<=lo<=hi<=p.len(),
        cursor(x,i,lo),cursor(y,j,lo),cursor(x,i,hi),cursor(y,j,hi)
    ensures p.take(hi).filter(accept)==p.take(lo).filter(accept)
    decreases hi
{
    if hi>lo {
        gap(p,accept,x,y,i,j,lo,hi-1);
        let k=(hi-1) as usize;
        if x.contains(k) {let h=x.index_of(k);assert(false);}
        if y.contains(k) {let h=y.index_of(k);assert(false);}
        assert(!accept(p[hi-1]));
        p.lemma_take_succ_push(hi-1);
        p.take(hi-1).lemma_filter_push(p[hi-1],accept);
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
