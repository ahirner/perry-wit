verus! {
use crate::member::property;
#[verifier::opaque]
spec fn builtin(t:&TypeTable,v:Value,key:Property,d:Value)->bool {
    use crate::{Aggregate,Ty,TyKind,Primitive};
    let k=t.form(v.ty);
    let list=k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_));
    let open=d==Value::dynamic(Provenance::Open);
    match (key,k) {
        (_, TyKind::Bottom|TyKind::Void|TyKind::Null|TyKind::Never)=>false,
        (Property::Field(n),TyKind::RecordLiteral(p)|TyKind::Fixed(Aggregate::Record(p)))=>{
            !crate::records::needed(t.data.props(p),n) && d==Value::scalar(Ty::VOID)
        },
        (Property::Field(n),TyKind::Instance(owner,p))=>{
            d==if crate::records::needed(t.data.props(p),n) {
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

spec fn access(a:Access)->Fact {
    match (a.object,a.port) {
        (Object::Exposed,Port::Read(r))=>Fact::Publish(r,Value::dynamic(Provenance::Open)),
        _=>Fact::Site(a),
    }
}
impl Property {
    spec fn could_skip(self,t:&TypeTable)->bool {
        match self {
            Property::Field(n)=>crate::array_position(t.spelling(n)) matches Some(i) && i>0,
            k=>k.positions() && k!=Property::Item(0),
        }
    }
}
pub(super) closed spec fn delivery(t:&TypeTable,u:Use,v:Value,f:Fact) -> bool {
    match u {
        Use::Copy(i)=>f==Fact::Publish(i,v),
        Use::Resolve(id,i) => f==Fact::Publish(i,if v.ty==crate::Ty::PENDING {v}
            else {Value{ty:crate::Ty::PENDING,origin:Provenance::Object(id)}}),
        Use::Resume(p,i) => if v.ty==crate::Ty::PENDING {
            v.identity() matches Some(o) && f==access(Access{group:0,object:o,property:p,port:Port::Read(i)})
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
        Use::Capability(group,i,p,port) =>
            v.identity() matches Some(o) && f==Fact::Consume(i,Use::Name(group,if o is Exposed {Object::Local(crate::OriginId::module(0))} else {o},p,port)),
        Use::Select(group,key,p,port) =>
            v.identity() matches Some(o) && (p==Part::Gap ==> t.form(v.ty) is ListLiteral || (t.form(v.ty) matches crate::TyKind::Fixed(crate::Aggregate::Array(_)))) &&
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
    &&& w.object is Local && w.destination() is None && w.object==r.object
    &&& crate::property::sees(t,r.property,w.property)
    &&& (w.port,r.port) matches (Port::Write(x),Port::Read(y)) && f==
        if w.property matches Selector::Member(Part::Retained,_) &&
            r.property matches Selector::Member(Part::Getter|Part::Setter,_) {
            Fact::Site(Access{object:Object::Local(crate::relation::OriginId::module(0)),..r})
        } else if w.property matches Selector::Member(Part::Redefined|Part::Descriptor|Part::Retained,_) &&
            !(r.property matches Selector::Member(Part::Getter|Part::Setter,_)) {
            Fact::Publish(y,Value::dynamic(Provenance::Open))
        } else {Fact::Consume(x,Use::Copy(y))}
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
}

verus! {
pub(super) open spec fn least(t:&TypeTable,seed:Facts,z:Facts)->bool {
    closed(t,z) && seed<=z && forall |w:Facts| #[trigger] closed(t,w) && seed<=w ==> z<=w
}
}
