verus! {
use crate::member::{identity,property};

type Regions<A> = spec_fn(A)->Option<int>;

impl Fact {
    spec fn fits(self,n:Regions<Slot>,m:Regions<crate::OriginId>)->bool {
        let c=n(self.sink());
        &&& c is Some
        &&& self matches Self::Consume(i,_) ==> n(i)==c && n(self.operand(i))==c
        &&& match self {
            Self::Publish(_,Datum::Value(Value{origin:Provenance::Object(o),..})) |
            Self::Site(Access{object:Object::Local(o),..}) |
            Self::Consume(_,Use::Resolve(o,_)|Use::Name(_,Object::Local(o),..)|Use::Capability(_,o,..))=>m(o)==c,
            _=>true,
        }
    }
}

pub(super) open spec fn select(group:u32,r:Reference) -> Fact {
    if r.edit.part().selector(Property::Any) is Has && r.edit.port() is Read {
        Fact::Publish(r.edit.port().slot(),Datum::Value(Value::scalar(crate::Ty::BOOLEAN)))
    } else { Fact::Consume(r.owner(),Use::Select(if r.edit.port() is Write {group}else{0},r.key,r.edit.part(),r.edit.port())) }
}

#[verifier::opaque]
pub(super) open spec fn builtin(t:&TypeTable,v:Value,key:Property,d:Datum)->bool {
    use crate::{Aggregate,Ty,TyKind,Primitive};
    let k=t.form(v.ty);
    let list=k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_));
    let open=d==Datum::Value(Value::dynamic(Provenance::Open));
    match (key,k) {
        (_, TyKind::Bottom|TyKind::Void|TyKind::Null|TyKind::Never)=>false,
        (Property::Field(n),TyKind::RecordLiteral(p)|TyKind::Fixed(Aggregate::Record(p)))=>{
            !t.data.props(p).any(|x:crate::ObjectProp|x.name==n && !x.optional) && d==Datum::Value(Value::scalar(Ty::VOID))
        },
        (Property::Field(n),TyKind::Instance(owner,p))=>{
            d==Datum::Value(if t.data.props(p).any(|x:crate::ObjectProp|x.name==n && !x.optional) {
                Value::scalar(Ty::VOID)
            } else {Value::dynamic(Provenance::Inherited(owner,n))})
        },
        (Property::Field(n),TyKind::Native(h))=>match crate::root::getter(t,h,n) {
            Some(crate::root::Getter::Buffer)=>d==Datum::Value(Value{ty:t.buffer,origin:Provenance::Open}),
            Some(_)=>d==Datum::Value(Value::scalar(Ty::NUMBER)),
            None=>open,
        },
        (Property::Field(n),_) if (list || k is Literal || k==TyKind::Scalar(Primitive::String)) && t.spelling(n)==b"length"@ =>
            d==Datum::Value(Value::scalar(Ty::NUMBER)),
        (Property::Item(_)|Property::Index,_)=>if list {d==Datum::Value(Value::scalar(Ty::VOID))} else {open},
        _=>open,
    }
}

pub(super) open spec fn arrival(i:Slot,d:Datum)->Fact {
    match d {
        Datum::Value(_)=>Fact::Publish(i,d),
        Datum::Descriptor(p,k)=>Fact::Declare(i,p,k),
    }
}
pub(super) open spec fn access(a:Access)->Fact {
    match (a.object,a.port) {
        (Object::Exposed,Port::Read(r))=>Fact::Publish(r,Datum::Value(Value::dynamic(Provenance::Open))),
        _=>Fact::Site(a),
    }
}
pub(super) open spec fn delivery(t:&TypeTable,u:Use,d:Datum,f:Fact) -> bool {
    match (u,d) {
        (Use::Copy(i),_) => f==arrival(i,d),
        (Use::Resolve(id,i),Datum::Value(v))=> f==Fact::Publish(i,Datum::Value(if v.ty==crate::Ty::PENDING {v}
            else {Value{ty:crate::Ty::PENDING,origin:Provenance::Object(id)}})),
        (Use::Resume(p,i),Datum::Value(v)) => if v.ty==crate::Ty::PENDING {
            identity(v) matches Some(o) && f==access(Access{group:0,object:o,property:p,port:Port::Read(i)})
        } else {p is Fulfilled && f==Fact::Publish(i,d)},
        (Use::Callable(i,test),Datum::Value(v)) => {
            use crate::FuncIdentity::*;
            match t.form(v.ty) {
                TyKind::Func(Static(k)|Fresh(k)|Capturing(k))=>
                    (test matches Some((mask,yes)) ==> ((k.0 & mask)!=0)==yes) && f==Fact::Publish(i,d),
                _=>false,
            }
        },
        (Use::Builtin(key,out),Datum::Value(v)) =>
            f matches Fact::Publish(i,d) && i==out && builtin(t,v,key,d),
        (Use::Unary(op,out),Datum::Value(v)) =>
            f==Fact::Publish(out,Datum::Value(op.result(t.form(v.ty),v))),
        (Use::Binary(op,r,out),Datum::Value(v)) =>
            f==Fact::Consume(r,Use::Unary(Apply::Right(op,Operand::of(t.form(v.ty))),out)),
        (Use::Capability(group,channel,i,p,port),Datum::Value(v)) =>
            identity(v) matches Some(o) && f==Fact::Consume(i,Use::Name(group,if o is Exposed {Object::Local(channel)} else {o},p,port)),
        (Use::Select(group,key,p,port),Datum::Value(v)) =>
            identity(v) matches Some(o) && (p==Part::Gap ==> t.form(v.ty) is ListLiteral || (t.form(v.ty) matches crate::TyKind::Fixed(crate::Aggregate::Array(_)))) &&
            f==match key {
                Key::Fixed(n) => access(Access{group,object:o,property:p.selector(n),port}),
                Key::Capture(id) => access(Access{group,object:o,property:Selector::Capture(id),port}),
                Key::Computed(i) => Fact::Consume(i,Use::Name(group,o,p,port)),
            },
        (Use::Name(group,o,p,port),Datum::Value(v)) =>
            (p==Part::Gap ==> match property(v) {
                Property::Field(n)=>crate::array_position(t.spelling(n)) matches Some(i) && i>0,
                k=>k.positions() && k!=Property::Item(0),
            }) && f==access(Access{group,object:o,property:p.selector(property(v)),port}),
        _ => false,
    }
}

pub(super) type Facts = ISet<Fact>;
pub(super) open spec fn facts<A>(s:Seq<A>)->ISet<A> { ISet::new(|x:A|s.contains(x)) }

pub(super) open spec fn projection(i:Slot,p:Part,k:Property) -> Fact {
    Fact::Publish(i,Datum::Descriptor(p,crate::property::canonical(k)))
}
/// Only a shared allocation can justify a directed copy. Exposure
/// expresses uncertainty about a receiver, never a shared identity.
pub(super) open spec fn observes(t:&TypeTable,w:Access,r:Access,f:Fact)->bool {
    &&& w.object is Local && w.destination() is None && w.object==r.object && w.port is Write && r.port is Read && crate::property::sees(t,r.property,w.property)
    &&& f==match w.property {
        _ if matches!(w.property,Selector::Member(Part::Redefined|Part::Descriptor,_)) && !matches!(r.property, Selector::Member(Part::Getter|Part::Setter,_))=>
            Fact::Publish(r.at(),Datum::Value(Value::dynamic(Provenance::Open))),
        _=>Fact::Consume(w.at(),Use::Copy(r.at())),
    }
}
#[verifier::opaque]
pub(super) open spec fn interaction(t:&TypeTable,x:Fact,y:Fact,f:Fact) -> bool {
    match (x,y) {
        (Fact::Publish(i,d),Fact::Consume(j,u)) | (Fact::Consume(j,u),Fact::Publish(i,d)) =>
            i==j && delivery(t,u,d,f),
        (Fact::Site(a),Fact::Site(b)) =>
            observes(t,a,b,f) || observes(t,b,a,f),
        (Fact::Declare(i,p,k),_) => x==y && f==projection(i,p,k),
        _ => false,
    }
}

pub(super) open spec fn closed(t:&TypeTable,w:Facts) -> bool {
    forall |x:Fact,y:Fact,f:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f) ==> w.contains(f)
}
pub(super) open spec fn solution(t:&TypeTable,s:Facts,w:Facts) -> bool {
    closed(t,w) && s<=w && equivalent(t,s,w)
}
pub(super) open spec fn equivalent(t:&TypeTable,a:Facts,b:Facts)->bool {
    forall |z:Facts| #[trigger] closed(t,z) ==> (a<=z <==> b<=z)
}

use crate::{adapters::Trace,law::{Match,row,owner}};

/// A firing has at most one consequence. A diagonal firing needs no lookup.
/// The two selectors are independent so the model accounts for candidate misses.
#[verifier::reject_recursive_types(A)]
pub(super) ghost struct Rules<A> {
    pub query: Match<A>,
    pub yields: spec_fn(A,A,A)->bool,
}
#[verifier::reject_recursive_types(A)]
pub(super) ghost struct Cut<A> {
    pub log: crate::adapters::Trace<A>,
    pub seed: Seq<A>,
}
impl<A> Cut<A> {
    pub(super) open spec fn all(self)->ISet<A> { facts(self.log.items).union(facts(self.seed)) }
    pub(super) open spec fn seeded(self,z:Trace<A>)->bool {
        self.log.items.is_prefix_of(z.items) && self.all()==facts(z.items) &&
            z.offers==self.log.offers+self.seed.len() && z.reads==self.log.reads
    }
}

impl<A> Rules<A> {
    pub(super) open spec fn active(self,x:A,y:A)->bool {
        exists |f:A| #[trigger] (self.yields)(x,y,f)
    }
    pub(super) open spec fn valid(self)->bool {
        &&& forall |x:A,y:A| #[trigger] (self.query)(x,y) ==> x!=y && (self.query)(y,x)
        &&& forall |x:A,y:A,f:A| #[trigger] (self.yields)(x,y,f) ==>
            (self.yields)(y,x,f) && (x==y || (self.query)(x,y))
    }
    pub(super) open spec fn closed(self,z:ISet<A>)->bool {
        forall |x:A,y:A,f:A| z.contains(x) && z.contains(y) && #[trigger] (self.yields)(x,y,f) ==> z.contains(f)
    }
    spec fn work(self,h:Seq<A>,m:Match<A>)->nat {
        crate::law::total(crate::law::arrivals(h),|r:(Seq<A>,A)|row(r.0,r.1,m).len()+m(r.1,r.1) as nat)
    }
    pub(super) open spec fn effect(self,h:Seq<A>,a:A,f:A)->bool {
        (self.yields)(a,a,f) || exists |b:A| h.contains(b) && #[trigger] (self.yields)(a,b,f)
    }
    pub(super) open spec fn image(self,h:Seq<A>,a:A,q:ISet<A>,r:ISet<A>)->bool {
        forall |f:A| #[trigger] r.contains(f) <==> q.contains(f) || self.effect(h,a,f)
    }
    pub(super) open spec fn count(self,h:Seq<A>,a:A)->nat {
        row(h,a,|x:A,y:A|self.active(x,y)).len()+self.active(a,a) as nat
    }
    pub(super) open spec fn step(self,l:Trace<A>,r:Trace<A>,i:int,visits:usize)->bool {
        self.observed(l,r,l.items.take(i),l.items[i],visits as int)
    }
    pub(super) open spec fn observed(self,l:Trace<A>,r:Trace<A>,p:Seq<A>,a:A,visits:int)->bool {
        let seen=row(p,a,self.query);
        &&& l.items.is_prefix_of(r.items)
        &&& self.image(p,a,facts(l.items),facts(r.items))
        &&& r.reads==l.reads.push(a)+seen && visits==seen.len()
        &&& r.offers==l.offers+self.count(p,a)<=l.offers+seen.len()+self.active(a,a) as nat
    }

    /// The actual insertion order is a finite derivation for every accepted fact.
    spec fn made(self,h:Seq<A>,f:A)->bool {
        exists |x:A,y:A| h.contains(x) && h.contains(y) && #[trigger] (self.yields)(x,y,f)
    }
    pub(super) closed spec fn trace(self,s:ISet<A>,h:Seq<A>)->bool {
        forall |i:int| 0<=i<h.len() ==> s.contains(#[trigger] h[i]) || self.made(h.take(i),h[i])
    }
    pub(super) closed spec fn paid(self,b:Cut<A>,z:Trace<A>,p:Seq<A>)->bool {
        let x=b.log;
        let send=|x:A,y:A|self.active(x,y);
        &&& x.items.is_prefix_of(p)
        &&& z.offers+self.work(x.items,send)==x.offers+b.seed.len()+self.work(p,send)
        &&& z.reads.len()+self.work(x.items,self.query)+x.items.len()==x.reads.len()+self.work(p,self.query)+p.len()
    }
    pub(super) closed spec fn progress(self,b:Cut<A>,z:Trace<A>,i:int)->bool {
        let p=z.items.take(i);
        &&& self.paid(b,z,p) && self.trace(b.all(),z.items)
        &&& b.all()<=facts(z.items)
        &&& forall |x:A,y:A,f:A| p.contains(x) && p.contains(y) && #[trigger] (self.yields)(x,y,f) ==> z.items.contains(f)
    }
    pub(super) proof fn start(self,b:Cut<A>,z:Trace<A>)
        requires self.closed(facts(b.log.items)),b.seeded(z)
        ensures self.progress(b,z,b.log.items.len() as int)
    {
        broadcast use Seq::<_>::lemma_index_contains;
        assert(z.items.take(b.log.items.len() as int) =~= b.log.items);
    }
    pub(super) proof fn advance(self,b:Cut<A>,l:Trace<A>,r:Trace<A>,i:int,visits:usize)
        requires self.valid(),0<=i<l.items.len(),self.progress(b,l,i),self.step(l,r,i,visits),r.items.no_duplicates()
        ensures self.progress(b,r,i+1)
    {
        broadcast use {crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_index_contains};
        let h=l.items;
        let k=r.items;
        let p=h.take(i);
        let a=h[i];
        let z=k.take(i+1);
        assert(z =~= p.push(a));
        assert(b.log.items.is_prefix_of(z));
        assert forall |j:int| 0<=j<k.len() implies b.all().contains(#[trigger] k[j]) || self.made(k.take(j),k[j]) by {
            if j<h.len() {assert(k.take(j) =~= h.take(j));assert(k[j]==h[j]);} else {
                if h.contains(k[j]) {let v=h.index_of(k[j]);assert(k[v]==k[j]);assert(false);}
                assert(facts(k).contains(k[j]));
                assert(self.effect(p,a,k[j]));
                assert(k.take(j).contains(a));
                assert(facts(p)<=facts(k.take(j)));
                assert(self.made(k.take(j),k[j]));
            }
        }
        assert forall |x:A,y:A,f:A| z.contains(x) && z.contains(y) && #[trigger] (self.yields)(x,y,f)
            implies k.contains(f) by {
            if x==a || y==a {assert(self.effect(p,a,f));}
            assert(facts(k).contains(f));
        }
    }

    proof fn sound(self,s:ISet<A>,h:Seq<A>,w:ISet<A>)
        requires self.trace(s,h),s<=w,self.closed(w)
        ensures facts(h)<=w
        decreases h.len()
    {
        if h.len()>0 {
            let v=h.take(h.len()-1);
            assert forall |i:int| 0<=i<v.len() implies s.contains(#[trigger] v[i]) || self.made(v.take(i),v[i]) by {
                assert(v.take(i) =~= h.take(i));
            }
            self.sound(s,v,w);
            assert(h =~= v.push(h.last()));
            assert(w.contains(h.last()));
        }
    }
    pub(super) open spec fn saturated(self,b:Cut<A>,z:Trace<A>)->bool {
        let h=z.items;
        let start=b.log.items.len() as int;
        let s=b.all();
        let out=facts(h);
        &&& self.paid(b,z,h) && self.trace(s,h) && self.closed(out) && s<=out
        &&& forall |w:ISet<A>| #[trigger] self.closed(w) ==> (s<=w <==> out<=w)
        &&& forall |v:Seq<A>| #[trigger] self.trace(s,v) ==> facts(v)<=out
        &&& forall |i:int,j:int,k:int,m:Match<A>| 0<=i<=j<h.len() ==>
            #[trigger] owner(h,start,k,m,h[j],h[i]) == (k==j && m(h[j],h[i]) && j>=start)
    }
    pub(super) proof fn finish(self,b:Cut<A>,z:Trace<A>)
        requires self.valid(),self.progress(b,z,z.items.len() as int),z.items.no_duplicates()
        ensures self.saturated(b,z)
    {
        broadcast use crate::law::arrival;
        let h=z.items;
        let s=b.all();
        let out=facts(h);
        assert(h.take(h.len() as int) =~= h);
        assert(self.closed(out));
        assert forall |w:ISet<A>| #[trigger] self.closed(w) && s<=w implies out<=w by {self.sound(s,h,w);}
        assert forall |v:Seq<A>| #[trigger] self.trace(s,v) implies facts(v)<=out by {self.sound(s,v,out);}
    }
}

pub(super) open spec fn untouched(t:&TypeTable,w:Facts,new:Facts,z:Facts,c:Facts)->bool {
    &&& forall |f:Fact| #[trigger] c.contains(f) ==> !new.contains(f)
    &&& forall |x:Fact,y:Fact,f:Fact| z.contains(x) && z.contains(y) && #[trigger] interaction(t,x,y,f)
        && c.contains(f) && !w.contains(f) ==> c.contains(x) && !w.contains(x) || c.contains(y) && !w.contains(y)
}
/// Every partition respected by the seeds survives arbitrary propagation.
/// Unassigned slots and objects remain outside the solution.
spec fn scope(n:Regions<Slot>,m:Regions<crate::OriginId>)->Facts { ISet::new(|f:Fact|f.fits(n,m)) }
pub(super) closed spec fn incremental(t:&TypeTable,w:Facts,new:Facts,z:Facts)->bool {
    let s=w.union(new);
    &&& forall |base:Facts,body:spec_fn(Facts)->bool| #[trigger] crate::law::generated(base,new,body) ==>
        forall |u:Facts| #[trigger] closed(t,u) ==> (z<=u <==> (w<=u && base<=u && body(u)))
    &&& solution(t,s,z)
    &&& forall |q:crate::quotient::Rename,a:Facts,x:Facts| #![trigger crate::quotient::project(a,q), solution(t,a,x)]
        crate::quotient::project(a,q)==s && solution(t,a,x) ==> crate::quotient::reflects(t,q,a,x,z)
    &&& forall |a:Facts| #[trigger] equivalent(t,a,w) ==> solution(t,a.union(new),z)
    &&& forall |p:Facts,r:Facts| #[trigger] solution(t,p,r) ==> (s<=p ==> z<=r) && (p==s ==> z==r) &&
        (z==p ==> z==r)
    &&& forall |p:Facts| #[trigger] equivalent(t,z.union(p),s.union(p))
    &&& forall |c:Facts| #[trigger] untouched(t,w,new,z,c) ==> z.intersect(c)==w.intersect(c)
    &&& forall |n:Regions<Slot>,m:Regions<crate::OriginId>| {
        let allowed=#[trigger] scope(n,m);
        s<=allowed ==> z<=allowed
    }
}
broadcast proof fn upper<T>(a:ISet<T>,b:ISet<T>,u:ISet<T>)
    ensures #[trigger] a.union(b).subset_of(u) <==> (a<=u && b<=u)
{}
pub(super) proof fn finish(t:&TypeTable,w:Facts,new:Facts,z:Facts)
    requires solution(t,w.union(new),z),
    ensures incremental(t,w,new,z)
{
    broadcast use {upper,crate::quotient::quotient};
    let s=w.union(new);
    assert forall |u:Facts| #[trigger] closed(t,u) implies
        (z<=u <==> (w<=u && new<=u)) by {}
    assert forall |p:Facts,r:Facts| #[trigger] solution(t,p,r) implies (s<=p ==> z<=r) &&
        (p==s ==> z==r) && (z==p ==> z==r) by {
        if p==s || z==p {assert(z =~= r);}
    }
    assert forall |c:Facts| #[trigger] untouched(t,w,new,z,c) implies z.intersect(c)==w.intersect(c) by {
        let cap=ISet::new(|x:Fact| z.contains(x) && (w.contains(x) || !c.contains(x)));
        assert(s<=cap); assert(closed(t,cap)); assert(z<=cap);
        assert(z.intersect(c) =~= w.intersect(c));
    }
    reveal(interaction);
    reveal(builtin);
    assert forall |n:Regions<Slot>,m:Regions<crate::OriginId>| s<=#[trigger] scope(n,m)
        implies z<=scope(n,m) by {
        let cap=ISet::new(|f:Fact|f.fits(n,m));
        assert(closed(t,cap));assert(z<=cap);
    }
}
}
