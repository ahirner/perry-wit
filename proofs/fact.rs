verus! {
use crate::member::{identity,property};

impl Fact {
    pub(super) open spec fn fits(self,n:ISet<Slot>,m:ISet<crate::OriginId>)->bool {
        match self {
            Fact::Publish(i,d) => n.contains(i) && (d matches Datum::Value(Value{origin:Provenance::Object(o),..}) ==> m.contains(o)),
            Fact::Declare(i,..)=>n.contains(i),
            Fact::Site(a)=>(a.object matches Object::Local(id) ==> m.contains(id)) && n.contains(a.at()),
            Fact::Consume(i,u)=>n.contains(i) && match u {
                Use::Resolve(o,j)=>m.contains(o) && n.contains(j),
                Use::Copy(j)|Use::Resume(_,j)|Use::Callable(j)|Use::Builtin(_,j)|Use::Unary(_,j)=>n.contains(j),
                Use::Binary(_,r,j)=>n.contains(r) && n.contains(j),
                Use::Select(k,_,p)=>n.contains(p.slot()) && (k matches Key::Computed(j) ==> n.contains(j)),
                Use::Name(o,_,p)=>n.contains(p.slot()) && (o matches Object::Local(a) ==> m.contains(a)),
            },
        }
    }
}

pub(super) open spec fn select(r:Reference) -> Fact {
    if r.edit.part().selector(Property::Any) is Has && r.edit.port() is Read {
        Fact::Publish(r.edit.port().slot(),Datum::Value(Value::scalar(crate::Ty::BOOLEAN)))
    } else { Fact::Consume(r.owner(),Use::Select(r.key,r.edit.part(),r.edit.port())) }
}

#[verifier::opaque]
pub(super) open spec fn builtin(t:&TypeTable,v:Value,key:Property,d:Datum)->bool {
    use crate::{Aggregate,Ty,TyKind,Primitive};
    let k=t.form(v.ty);
    let list=k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_));
    match (key,k) {
        (_, TyKind::Open|TyKind::Dynamic)=>d==Datum::Value(Value::dynamic(Provenance::Open)),
        (Property::Field(n),TyKind::RecordLiteral(p)|TyKind::Fixed(Aggregate::Record(p)))=>{
            !t.data.props(p).any(|x:crate::ObjectProp|x.name==n && !x.optional) && d==Datum::Value(Value::scalar(Ty::VOID))
        },
        (Property::Field(n),_)=>(list || k is Literal || k==TyKind::Scalar(Primitive::String)) && t.spelling(n)==b"length"@ && d==Datum::Value(Value::scalar(Ty::NUMBER)),
        (Property::Item(_)|Property::Index,_)=>list && d==Datum::Value(Value::scalar(Ty::VOID)),
        _=>false,
    }
}

pub(super) open spec fn delivery(t:&TypeTable,u:Use,d:Datum,f:Fact) -> bool {
    match (u,d) {
        (Use::Copy(t),Datum::Descriptor(p,n)) => f==Fact::Declare(t,p,n),
        (Use::Copy(t),Datum::Value(_)) => f==Fact::Publish(t,d),
        (Use::Resolve(id,i),Datum::Value(v))=> f==Fact::Publish(i,Datum::Value(if v.ty==crate::Ty::PENDING {v}
            else {Value{ty:crate::Ty::PENDING,origin:Provenance::Object(id)}})),
        (Use::Resume(p,i),Datum::Value(v)) => if v.ty==crate::Ty::PENDING {
            identity(v) matches Some(o) && f==Fact::Site(Access{object:o,property:p,port:Port::Read(i)})
        } else {p is Fulfilled && f==Fact::Publish(i,d)},
        (Use::Callable(i),Datum::Value(v)) => (t.form(v.ty) is Func) && f==Fact::Publish(i,d),
        (Use::Builtin(key,out),Datum::Value(v)) =>
            f matches Fact::Publish(i,d) && i==out && builtin(t,v,key,d),
        (Use::Unary(op,out),Datum::Value(v)) =>
            f==Fact::Publish(out,Datum::Value(op.result(t.form(v.ty),v.origin))),
        (Use::Binary(op,r,out),Datum::Value(v)) =>
            f==Fact::Consume(r,Use::Unary(Apply::Right(op,Operand::of(t.form(v.ty))),out)),
        (Use::Select(key,p,port),Datum::Value(v)) =>
            identity(v) matches Some(o) && (p==Part::Gap ==> t.form(v.ty) is ListLiteral || (t.form(v.ty) matches crate::TyKind::Fixed(crate::Aggregate::Array(_)))) &&
            f==match key {
                Key::Fixed(n) => Fact::Site(Access{object:o,property:p.selector(n),port}),
                Key::Capture(id) => Fact::Site(Access{object:o,property:Selector::Capture(id),port}),
                Key::Computed(i) => Fact::Consume(i,Use::Name(o,p,port)),
            },
        (Use::Name(o,p,port),Datum::Value(v)) =>
            (p==Part::Gap ==> match property(v) {
                Property::Field(n)=>crate::array_position(t.spelling(n)) matches Some(i) && i>0,
                k=>k.positions() && k!=Property::Item(0),
            }) && f==Fact::Site(Access{object:o,property:p.selector(property(v)),port}),
        _ => false,
    }
}

pub(super) type Facts = ISet<Fact>;
pub(super) open spec fn facts(s:Seq<Fact>)->Facts { ISet::new(|x:Fact|s.contains(x)) }

pub(super) open spec fn projection(i:Slot,p:Part,k:Property) -> Fact {
    Fact::Publish(i,Datum::Descriptor(p,crate::property::canonical(k)))
}
pub(super) open spec fn interaction(t:&TypeTable,x:Fact,y:Fact,f:Fact) -> bool {
    match (x,y) {
        (Fact::Publish(i,d),Fact::Consume(j,u)) | (Fact::Consume(j,u),Fact::Publish(i,d)) =>
            i==j && delivery(t,u,d,f),
        (Fact::Site(a),Fact::Site(b)) =>
            f matches Fact::Consume(s,Use::Copy(r)) && a.pair(b,t,s,r),
        (Fact::Declare(i,p,k),_) => x==y && f==projection(i,p,k),
        _ => false,
    }
}

pub(super) open spec fn fires(t:&TypeTable,x:Fact,y:Fact)->bool {
    exists |f:Fact| #[trigger] interaction(t,x,y,f)
}
pub(super) open spec fn closed(t:&TypeTable,w:Facts) -> bool {
    forall |x:Fact,y:Fact,f:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f) ==> w.contains(f)
}
pub(super) open spec fn solution(t:&TypeTable,s:Facts,w:Facts) -> bool {
    closed(t,w) && s<=w && forall |z:Facts| #[trigger] closed(t,z) && s<=z ==> w<=z
}
spec fn equivalent(t:&TypeTable,a:Facts,b:Facts)->bool {
    forall |z:Facts| #[trigger] closed(t,z) ==> (a<=z <==> b<=z)
}

enum Derivation { Input(Fact), Step(Fact,Box<Self>,Box<Self>) }
impl Derivation {
    spec fn conclusion(self)->Fact {
        match self { Self::Input(f)|Self::Step(f,_,_)=>f }
    }
    spec fn proves(self,t:&TypeTable,s:Facts)->bool decreases self {
        match self {
            Self::Input(f)=>s.contains(f),
            Self::Step(f,x,y)=>x.proves(t,s) && y.proves(t,s) &&
                interaction(t,x.conclusion(),y.conclusion(),f),
        }
    }
    proof fn sound(self,t:&TypeTable,s:Facts,z:Facts)
        requires self.proves(t,s),closed(t,z),s<=z
        ensures z.contains(self.conclusion())
        decreases self
    {
        if let Self::Step(f,x,y)=self {
            x.sound(t,s,z);
            y.sound(t,s,z);
        }
    }
}
spec fn finite(t:&TypeTable,s:Facts)->Facts {
    ISet::new(|f:Fact| exists |d:Derivation| #[trigger] d.proves(t,s) && d.conclusion()==f)
}
proof fn completeness(t:&TypeTable,s:Facts,z:Facts)
    requires solution(t,s,z)
    ensures z==finite(t,s)
{
    let w=finite(t,s);
    assert forall |f:Fact| #[trigger] s.contains(f) implies w.contains(f) by {assert(Derivation::Input(f).proves(t,s));}
    assert forall |x:Fact,y:Fact,f:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f)
        implies w.contains(f) by {
        let a=choose |d:Derivation|d.proves(t,s) && d.conclusion()==x;
        let b=choose |d:Derivation|d.proves(t,s) && d.conclusion()==y;
        assert(Derivation::Step(f,Box::new(a),Box::new(b)).proves(t,s));
    }
    assert(closed(t,w));assert(z<=w);
    assert forall |f:Fact| #[trigger] w.contains(f) implies z.contains(f) by {
        let d=choose |d:Derivation|d.proves(t,s) && d.conclusion()==f;
        d.sound(t,s,z);
    }
    assert(z =~= w);
}

pub(super) open spec fn frontier(t:&TypeTable,seeds:Facts,w:Facts,todo:Facts) -> bool {
    let b=w.union(todo);
    &&& forall |z:Facts| #[trigger] closed(t,z) && seeds<=z ==> b<=z
    &&& seeds<=b
    &&& forall |x:Fact,y:Fact,f:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f) ==> b.contains(f)
}
/// The batch contains exactly the results forced by the new fact and its partners.
/// Quantifying over upper bounds works for a prefix of either arrival order.
pub(super) open spec fn covers(t:&TypeTable,a:Fact,v:Facts,z:Facts)->bool {
    forall |b:Fact,f:Fact| (b==a || v.contains(b)) && #[trigger] interaction(t,a,b,f) ==> z.contains(f)
}
pub(super) open spec fn image(t:&TypeTable,a:Fact,v:Facts,q:Facts,r:Facts)->bool {
    crate::law::generated(q,r,|z:Facts|covers(t,a,v,z))
}
pub(super) open spec fn transition(t:&TypeTable,w:Facts,a:Fact,q:Facts,r:Facts)->bool {
    if w.contains(a) {q==r} else {image(t,a,w,q,r)}
}
pub(super) proof fn advance(t:&TypeTable,s:Facts,w:Facts,a:Fact,q:Facts,r:Facts)
    requires frontier(t,s,w,q.insert(a)),transition(t,w,a,q,r)
    ensures frontier(t,s,w.insert(a),r)
{
    let next=w.insert(a).union(r);
    assert(r<=r);
    assert forall |x:Fact,y:Fact,f:Fact| w.insert(a).contains(x) && w.insert(a).contains(y)
        && #[trigger] interaction(t,x,y,f) implies next.contains(f) by {
        if !w.contains(y) {assert(interaction(t,a,x,f));}
    }
    assert forall |z:Facts| s<=z && #[trigger] closed(t,z) implies next<=z by {
        assert(covers(t,a,w,z)); assert(r<=z);
    }
}

pub(super) open spec fn untouched(t:&TypeTable,w:Facts,new:Facts,z:Facts,c:Facts)->bool {
    &&& forall |f:Fact| #[trigger] c.contains(f) ==> !new.contains(f)
    &&& forall |x:Fact,y:Fact,f:Fact| z.contains(x) && z.contains(y) && #[trigger] interaction(t,x,y,f)
        && c.contains(f) && !w.contains(f) ==> c.contains(x) && !w.contains(x) || c.contains(y) && !w.contains(y)
}
spec fn scope(n:ISet<Slot>,m:ISet<crate::OriginId>)->Facts { ISet::new(|f:Fact|f.fits(n,m)) }
pub(super) closed spec fn incremental(t:&TypeTable,w:Facts,new:Facts,z:Facts)->bool {
    let s=w.union(new);
    &&& forall |base:Facts,body:spec_fn(Facts)->bool| #[trigger] crate::law::generated(base,new,body) ==>
        forall |u:Facts| #[trigger] closed(t,u) ==> (z<=u <==> (w<=u && base<=u && body(u)))
    &&& solution(t,s,z) && z==finite(t,s) && crate::quotient::sound(t,s,z)
    &&& forall |a:Facts| #[trigger] equivalent(t,a,w) ==> solution(t,a.union(new),z)
    &&& forall |p:Facts,r:Facts| #[trigger] solution(t,p,r) ==> (s<=p ==> z<=r) && (p==s ==> z==r) &&
        (z==p ==> z==r)
    &&& forall |p:Facts| #[trigger] equivalent(t,z.union(p),s.union(p))
    &&& forall |c:Facts| #[trigger] untouched(t,w,new,z,c) ==> z.intersect(c)==w.intersect(c)
    &&& forall |n:ISet<Slot>,m:ISet<crate::OriginId>| {
        let allowed=#[trigger] scope(n,m);
        s<=allowed ==> z<=allowed
    }
}
pub(super) proof fn finish(t:&TypeTable,w:Facts,new:Facts,z:Facts)
    requires frontier(t,w.union(new),z,ISet::empty()),
    ensures incremental(t,w,new,z)
{
    let s=w.union(new);
    assert(z.union(ISet::empty()) =~= z);
    assert(solution(t,s,z));
    completeness(t,s,z);
    crate::quotient::preserve(t,s,z);
    assert forall |base:Facts,body:spec_fn(Facts)->bool| #[trigger] crate::law::generated(base,new,body) implies
        forall |u:Facts| #[trigger] closed(t,u) ==> (z<=u <==> (w<=u && base<=u && body(u))) by {
        assert forall |u:Facts| #[trigger] closed(t,u) implies (z<=u <==> (w<=u && base<=u && body(u))) by {
            assert(new<=u <==> (base<=u && body(u)));
            assert(s<=u <==> z<=u);
        }
    }
    assert forall |a:Facts| #[trigger] equivalent(t,a,w) implies solution(t,a.union(new),z) by {
        assert forall |b:Facts| a.union(new)<=b && #[trigger] closed(t,b) implies z<=b by {
            assert(a<=b);assert(w<=b);assert(s<=b);
        }
    }
    assert forall |p:Facts| #[trigger] equivalent(t,z.union(p),s.union(p)) by {
        assert forall |b:Facts| #[trigger] closed(t,b) implies (z.union(p)<=b <==> s.union(p)<=b) by {
            if s.union(p)<=b {assert(s<=b);}
        }
    }
    assert forall |p:Facts,r:Facts| #[trigger] solution(t,p,r) implies (s<=p ==> z<=r) &&
        (p==s ==> z==r) && (z==p ==> z==r) by {
        if p==s || z==p {assert(z =~= r);}
    }
    assert forall |c:Facts| #[trigger] untouched(t,w,new,z,c) implies z.intersect(c)==w.intersect(c) by {
        let cap=ISet::new(|x:Fact| z.contains(x) && (w.contains(x) || !c.contains(x)));
        assert(s<=cap); assert(closed(t,cap)); assert(z<=cap);
        assert(z.intersect(c) =~= w.intersect(c));
    }
    reveal(builtin);
    assert forall |n:ISet<Slot>,m:ISet<crate::OriginId>| s<=#[trigger] scope(n,m)
        implies z<=scope(n,m) by {
        let cap=ISet::new(|f:Fact|f.fits(n,m));
        assert(closed(t,cap));assert(z<=cap);
    }
}
}
