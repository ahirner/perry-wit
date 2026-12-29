verus! {
use crate::member::{identity,property};

impl Fact {
    pub(super) open spec fn fits(self,n:ISet<Slot>,m:ISet<crate::OriginId>)->bool {
        match self {
            Fact::Publish(i,d) => n.contains(i) && (d matches Datum::Value(Value{origin:Provenance::Object(o),..}) ==> m.contains(o)),
            Fact::Declare(i,..)=>n.contains(i),
            Fact::Site(a)=>(a.object matches Object::Local(id) ==> m.contains(id)) && n.contains(a.at()),
            Fact::Consume(i,u)=>n.contains(i) && match u {
                Use::Copy(j)|Use::Callable(j)|Use::Builtin(_,j)|Use::Unary(_,j)=>n.contains(j),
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
pub(super) open spec fn derives(t:&TypeTable,w:Facts,f:Fact) -> bool {
    exists |x:Fact,y:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f)
}
pub(super) open spec fn closed(t:&TypeTable,w:Facts) -> bool {
    forall |x:Fact,y:Fact,f:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f) ==> w.contains(f)
}
pub(super) open spec fn solution(t:&TypeTable,s:Facts,w:Facts) -> bool {
    &&& s <= w && closed(t,w)
    &&& forall |z:Facts| s<=z && #[trigger] closed(t,z) ==> w<=z
}
pub(super) open spec fn scoped(s:Facts,n:ISet<Slot>,m:ISet<crate::OriginId>)->bool {
    forall |x:Fact| #[trigger] s.contains(x) ==> x.fits(n,m)
}
/// Copy cycles transport observations. Every one has a finite path from a seed or a computation.
use crate::law::{reachable,follow,Rule,stable,obstruction};
spec fn copy(f:Fact)->bool {f matches Fact::Consume(_,Use::Copy(_))}
#[verifier::opaque]
spec fn flow(t:&TypeTable,s:Facts,w:Facts,v:Value)->Rule<Slot> {
    |i:Slot,p:Option<Slot>| match p {
        None=>{
            let f=Fact::Publish(i,Datum::Value(v));
            s.contains(f) || exists |a:Fact,b:Fact| w.contains(a) && w.contains(b) && !copy(a) && !copy(b) && #[trigger] interaction(t,a,b,f)
        },
        Some(j)=>w.contains(Fact::Consume(j,Use::Copy(i))),
    }
}
pub(super) closed spec fn sourced(t:&TypeTable,s:Facts,w:Facts)->bool {
    forall |i:Slot,v:Value| #[trigger] w.contains(Fact::Publish(i,Datum::Value(v))) <==> reachable(flow(t,s,w,v),i)
}
proof fn paths(t:&TypeTable,s:Facts,w:Facts)
    requires solution(t,s,w)
    ensures sourced(t,s,w)
{
    reveal(flow);
    let justified=ISet::new(|f:Fact| w.contains(f) &&
        (f matches Fact::Publish(i,Datum::Value(v)) ==> reachable(flow(t,s,w,v),i)));
    assert forall |f:Fact| s.contains(f) implies #[trigger] justified.contains(f) by {
        if let Fact::Publish(i,Datum::Value(v))=f {follow(flow(t,s,w,v),None,i);}
    }
    assert forall |a:Fact,b:Fact,f:Fact| justified.contains(a) && justified.contains(b) && #[trigger] interaction(t,a,b,f)
        implies justified.contains(f) by {
        if let Fact::Publish(i,Datum::Value(v))=f {
            let r=flow(t,s,w,v);
            if let Fact::Consume(j,Use::Copy(_))=a { follow(r,Some(j),i); }
            else if let Fact::Consume(j,Use::Copy(_))=b { follow(r,Some(j),i); }
            else { follow(r,None,i); }
        }
    }
    assert(s<=justified);assert(closed(t,justified));assert(w<=justified);
    assert forall |i:Slot,v:Value| #[trigger] w.contains(Fact::Publish(i,Datum::Value(v))) <==> reachable(flow(t,s,w,v),i) by {
        let r=flow(t,s,w,v);
        let absent=|k:Slot| !w.contains(Fact::Publish(k,Datum::Value(v)));
        assert forall |k:Slot,p:Option<Slot>| #[trigger] r(k,p) && absent(k) implies p matches Some(j) && absent(j) by {
            let f=Fact::Publish(k,Datum::Value(v));
            if let Some(j)=p {
                assert(interaction(t,Fact::Publish(j,Datum::Value(v)),Fact::Consume(j,Use::Copy(k)),f));
            } else {
                let (a,b)=choose |a:Fact,b:Fact| w.contains(a) && w.contains(b) && !copy(a) && !copy(b) && #[trigger] interaction(t,a,b,f);
            }
        }
        assert(stable(r,absent));
        obstruction(r,i);
    }
}
pub(super) open spec fn exact(t:&TypeTable,s:Facts,w:Facts) -> bool {
    &&& solution(t,s,w) && sourced(t,s,w) && crate::quotient::sound(t,s,w)
    &&& forall |n:ISet<Slot>,m:ISet<crate::OriginId>| #[trigger] scoped(s,n,m) ==> scoped(w,n,m)
    &&& forall |f:Fact| #[trigger] w.contains(f) <==> s.contains(f) || derives(t,w,f)
    &&& forall |a:Facts,z:Facts| s<=a && #[trigger] solution(t,a,z) ==> w<=z && (s==a ==> w==z)
    &&& forall |a:Facts| #[trigger] solution(t,a,s) ==> w==s
}

pub(super) open spec fn frontier(t:&TypeTable,seeds:Facts,w:Facts,todo:Facts) -> bool {
    let b=w.union(todo);
    &&& seeds<=b
    &&& forall |x:Fact,y:Fact,f:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f) ==> b.contains(f)
    &&& forall |z:Facts| seeds<=z && #[trigger] closed(t,z) ==> b<=z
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
pub(super) open spec fn incremental(t:&TypeTable,w:Facts,new:Facts,z:Facts)->bool {
    &&& exact(t,w.union(new),z)
    &&& forall |s:Facts| #[trigger] solution(t,s,w) ==> exact(t,s.union(new),z)
    &&& forall |c:Facts| #[trigger] untouched(t,w,new,z,c) ==> z.intersect(c)==w.intersect(c)
}
pub(super) proof fn finish(t:&TypeTable,w:Facts,new:Facts,z:Facts)
    requires frontier(t,w.union(new),z,ISet::empty()),
    ensures incremental(t,w,new,z)
{
    assert(z.union(ISet::empty()) =~= z);
    assert(solution(t,w.union(new),z));
    least(t,w.union(new),z);
    assert forall |s:Facts| #[trigger] solution(t,s,w) implies exact(t,s.union(new),z) by {
        assert forall |b:Facts| s.union(new)<=b && #[trigger] closed(t,b) implies z<=b by {
            assert(s<=b);assert(w<=b);assert(w.union(new)<=b);
        }
        least(t,s.union(new),z);
    }
    assert forall |c:Facts| #[trigger] untouched(t,w,new,z,c) implies z.intersect(c)==w.intersect(c) by {
        let cap=ISet::new(|x:Fact| z.contains(x) && (w.contains(x) || !c.contains(x)));
        assert(w.union(new)<=cap);
        assert(closed(t,cap));
        assert(z<=cap);
        assert(z.intersect(c) =~= w.intersect(c));
    }
}
proof fn least(t:&TypeTable,s:Facts,w:Facts)
    requires solution(t,s,w)
    ensures exact(t,s,w)
{
    crate::quotient::preserve(t,s,w);
    paths(t,s,w);
    reveal(builtin);
    assert forall |n:ISet<Slot>,m:ISet<crate::OriginId>| #[trigger] scoped(s,n,m) implies scoped(w,n,m) by {
        let cap=ISet::new(|f:Fact|f.fits(n,m));
        assert(s<=cap); assert(closed(t,cap)); assert(w<=cap);
    }
    let n=ISet::new(|f:Fact| s.contains(f) || derives(t,w,f));
    assert forall |f:Fact| #[trigger] n.contains(f) implies w.contains(f) by {
        if derives(t,w,f) {
            let (x,y)=choose |x:Fact,y:Fact| w.contains(x) && w.contains(y) && #[trigger] interaction(t,x,y,f);
        }
    }
    assert(closed(t,n));
    assert(w<=n);
    assert forall |a:Facts,z:Facts| s<=a && #[trigger] solution(t,a,z) implies w<=z && (s==a ==> w==z) by {
        if s==a {assert(z<=w); assert(w =~= z);}
    }
    assert forall |a:Facts| #[trigger] solution(t,a,s) implies w==s by {assert(w<=s);assert(w =~= s);}
}
}
