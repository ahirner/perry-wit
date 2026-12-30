verus! {
use crate::member::{identity,property};

type Regions<A> = spec_fn(A)->Option<int>;

impl Fact {
    spec fn fits(self,n:Regions<Slot>,m:Regions<crate::OriginId>)->bool {
        let c=n(self.sink());
        &&& c is Some
        &&& self matches Self::Consume(i,_) ==> n(i)==c && n(self.operand(i))==c
        &&& match self {
            Self::Publish(_,Value{origin:Provenance::Object(o),..}) |
            Self::Site(Access{object:Object::Local(o),..}) |
            Self::Consume(_,Use::Resolve(o,_)|Use::Name(_,Object::Local(o),..)|Use::Capability(_,o,..))=>m(o)==c,
            _=>true,
        }
    }
}

pub(super) open spec fn select(group:u32,r:Reference) -> Fact {
    if r.edit.part().selector(Property::Any) is Has && r.edit.port() is Read {
        Fact::Publish(r.edit.port().slot(),Value::scalar(crate::Ty::BOOLEAN))
    } else { Fact::Consume(r.owner(),Use::Select(if r.edit.port() is Write {group}else{0},r.key,r.edit.part(),r.edit.port())) }
}

#[verifier::opaque]
pub(super) open spec fn builtin(t:&TypeTable,v:Value,key:Property,d:Value)->bool {
    use crate::{Aggregate,Ty,TyKind,Primitive};
    let k=t.form(v.ty);
    let list=k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_));
    let open=d==Value::dynamic(Provenance::Open);
    match (key,k) {
        (_, TyKind::Bottom|TyKind::Void|TyKind::Null|TyKind::Never)=>false,
        (Property::Field(n),TyKind::RecordLiteral(p)|TyKind::Fixed(Aggregate::Record(p)))=>{
            !t.data.props(p).any(|x:crate::ObjectProp|x.name==n && !x.optional) && d==Value::scalar(Ty::VOID)
        },
        (Property::Field(n),TyKind::Instance(owner,p))=>{
            d==if t.data.props(p).any(|x:crate::ObjectProp|x.name==n && !x.optional) {
                Value::scalar(Ty::VOID)
            } else {Value::dynamic(Provenance::Inherited(owner,n))}
        },
        (Property::Field(n),TyKind::Native(h))=>match crate::root::getter(t,h,n) {
            Some(crate::root::Getter::Buffer)=>d==Value{ty:t.buffer,origin:Provenance::Open},
            Some(_)=>d==Value::scalar(Ty::NUMBER),
            None=>open,
        },
        (Property::Field(n),_) if (list || k is Literal || k==TyKind::Scalar(Primitive::String)) && t.spelling(n)==b"length"@ =>
            d==Value::scalar(Ty::NUMBER),
        (Property::Item(_)|Property::Index,_)=>if list {d==Value::scalar(Ty::VOID)} else {open},
        _=>open,
    }
}

pub(super) open spec fn access(a:Access)->Fact {
    match (a.object,a.port) {
        (Object::Exposed,Port::Read(r))=>Fact::Publish(r,Value::dynamic(Provenance::Open)),
        _=>Fact::Site(a),
    }
}
impl Property {
    pub(super) open spec fn could_skip(self,t:&TypeTable)->bool {
        match self {
            Property::Field(n)=>crate::array_position(t.spelling(n)) matches Some(i) && i>0,
            k=>k.positions() && k!=Property::Item(0),
        }
    }
}
pub(super) open spec fn delivery(t:&TypeTable,u:Use,v:Value,f:Fact) -> bool {
    match u {
        Use::Copy(i)=>f==Fact::Publish(i,v),
        Use::Resolve(id,i) => f==Fact::Publish(i,if v.ty==crate::Ty::PENDING {v}
            else {Value{ty:crate::Ty::PENDING,origin:Provenance::Object(id)}}),
        Use::Resume(p,i) => if v.ty==crate::Ty::PENDING {
            identity(v) matches Some(o) && f==access(Access{group:0,object:o,property:p,port:Port::Read(i)})
        } else {p is Fulfilled && f==Fact::Publish(i,v)},
        Use::Callable(i,test) => {
            use crate::FuncIdentity::*;
            match t.form(v.ty) {
                TyKind::Func(Static(k)|Fresh(k)|Capturing(k))=>
                    (test matches Some((mask,yes)) ==> ((k.0 & mask)!=0)==yes) && f==Fact::Publish(i,v),
                _=>false,
            }
        },
        Use::Builtin(key,out) =>
            f matches Fact::Publish(i,d) && i==out && builtin(t,v,key,d),
        Use::Unary(op,out) =>
            f==Fact::Publish(out,op.result(t.form(v.ty),v)),
        Use::Binary(op,r,out) =>
            f==Fact::Consume(r,Use::Unary(Apply::Right(op,Operand::of(t.form(v.ty))),out)),
        Use::Capability(group,channel,i,p,port) =>
            identity(v) matches Some(o) && f==Fact::Consume(i,Use::Name(group,if o is Exposed {Object::Local(channel)} else {o},p,port)),
        Use::Select(group,key,p,port) =>
            identity(v) matches Some(o) && (p==Part::Gap ==> t.form(v.ty) is ListLiteral || (t.form(v.ty) matches crate::TyKind::Fixed(crate::Aggregate::Array(_)))) &&
            f==match key {
                Key::Fixed(n) => access(Access{group,object:o,property:p.selector(n),port}),
                Key::Capture(id) => access(Access{group,object:o,property:Selector::Capture(id),port}),
                Key::Computed(i) => Fact::Consume(i,Use::Name(group,o,p,port)),
            },
        Use::Name(group,o,p,port) =>
            (p==Part::Gap ==> property(t,v).could_skip(t)) && f==access(Access{group,object:o,property:p.selector(property(t,v)),port}),
    }
}

pub(super) type Facts = ISet<Fact>;
pub(super) open spec fn facts<A>(s:Seq<A>)->ISet<A> { ISet::new(|x:A|s.contains(x)) }

/// Only a shared allocation can justify a directed copy. Exposure
/// expresses uncertainty about a receiver, never a shared identity.
pub(super) open spec fn observes(t:&TypeTable,w:Access,r:Access,f:Fact)->bool {
    &&& w.object is Local && w.destination() is None && w.object==r.object && w.port is Write && r.port is Read && crate::property::sees(t,r.property,w.property)
    &&& f==match w.property {
        _ if matches!(w.property,Selector::Member(Part::Redefined|Part::Descriptor,_)) && !matches!(r.property, Selector::Member(Part::Getter|Part::Setter,_))=>
            Fact::Publish(r.at(),Value::dynamic(Provenance::Open)),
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

/// Every member of a derivation is a seed or has two earlier premises.
pub(super) open spec fn derived(t:&TypeTable,h:Seq<Fact>,f:Fact)->bool {
    exists |x:Fact,y:Fact| h.contains(x) && h.contains(y) && #[trigger] interaction(t,x,y,f)
}
pub(super) open spec fn trace(t:&TypeTable,s:Facts,h:Seq<Fact>)->bool {
    forall |i:int| 0<=i<h.len() ==> s.contains(#[trigger] h[i]) || derived(t,h.take(i),h[i])
}
pub(super) proof fn sound(t:&TypeTable,s:Facts,h:Seq<Fact>,w:Facts)
    requires trace(t,s,h),s<=w,closed(t,w)
    ensures facts(h)<=w
    decreases h.len()
{
    if h.len()>0 {
        let v=h.take(h.len()-1);
        assert(trace(t,s,v)) by {
            assert forall |i:int| 0<=i<v.len() implies s.contains(#[trigger] v[i]) || derived(t,v.take(i),v[i]) by {
                assert(v.take(i) =~= h.take(i));
            }
        }
        sound(t,s,v,w);
        assert(h =~= v.push(h.last()));
        assert(w.contains(h.last()));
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
