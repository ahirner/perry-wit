verus! {
use crate::{InstanceId,Primitive,TyKind,fact::{Fact,Datum,Facts,Use,closed,interaction}};
use crate::agenda::numeric;
spec fn preserves(b:InstanceId,z:Facts,t:&TypeTable,dst:Register,out:Register)->bool {
    let at=|r:Register,d:Datum| Fact::Publish(b.at(r),d);
    &&& forall |d:Datum| #[trigger] z.contains(at(out,d)) && d is Value ==> z.contains(at(dst,d))
    &&& forall |v:Value| #[trigger] z.contains(at(dst,Datum::Value(v))) ==> z.contains(at(out,numeric(t.form(v.ty))))
}
use crate::{fact::delivery,member::{Access as Site,identity,property},property::Selector};
/// Both address forms must publish the same edit when they resolve to the same key.
spec fn at(t:&TypeTable,p:Part,x:Value,k:Value,w:crate::Slot,present:bool)->bool {
    let n=property(k);
    let a=Port::Write(w);
    identity(x) matches Some(o) ==> {
        let field=if present {Selector::Member(Part::Data,n)}else{Selector::Absent(n)};
        let edit=Fact::Site(Site{object:o,property:field,port:a});
        &&& delivery(t,Use::Select(Key::Fixed(n),p,a),Datum::Value(x),edit)
        &&& delivery(t,Use::Name(o,p,a),Datum::Value(k),edit)
    }
}
spec fn occupancy(p:Part,present:bool)->bool {
    forall |t:&TypeTable,x:Value,k:Value,w:crate::Slot| #[trigger] at(t,p,x,k,w,present)
}
impl Summary {
    pub(super) closed spec fn element_at(self,z:Self,list:Register,key:Property,item:&ArrayElement,input:Option<Register>)->bool {
        let n=self.requests@.len() as Register;
        let vacant=item is Hole;
        z.effects@.last() matches Effect::Access(m) && {
            &&& m.base==list && m.receiver==list && m.key==Key::Fixed(key)
            &&& m.port==Port::Write(if vacant {n} else {input.unwrap()})
            &&& occupancy(m.part,!vacant)
            &&& if vacant {
                z.effects@==self.effects@.push(Effect::Literal(n,Value{ty:Ty::VOID,origin:Provenance::Missing})).push(Effect::Access(m))
            } else {z.effects@==self.effects@.push(Effect::Access(m))}
        }
    }

    /// An input arriving through a binding determines the numeric domain of
    /// both the expression and the write back, even after the initial visit.
    pub(super) closed spec fn updates(self,dst:Register,out:Register)->bool {
        forall |b:InstanceId,z:Facts,t:&TypeTable| #[trigger] self.instantiated(b,self.effects@.len(),z) &&
            #[trigger] closed(t,z) ==> preserves(b,z,t,dst,out)
    }
    pub(super) closed spec fn projects(self,z:Self,r:Reference<Register>,t:&TypeTable,out:Register)->bool {
        let n=self.requests@.len() as Register;
        let next=(n+1) as Register;
        let a=match r.access {Access::Assign(v)|Access::ReflectSet(v,_)=>v,_=>n};
        let recv=match r.access {Access::ReflectGet(x)|Access::ReflectSet(_,x)=>x,_=>None};
        let xs=self.effects@;
        let flag=Effect::Literal(n,Value::scalar(Ty::BOOLEAN));
        z.effects@.last() matches Effect::Access(m) && {
            &&& r.access matches Access::Update{prefix,..} ==> (m.port matches Port::Write(written) && (prefix==(out==written)))
            &&& out==if r.access is Assign {a} else {n}
            &&& z.requests@.len()==n+(r.access !is Assign) as int+(r.access is Delete || r.access is Update) as int
            &&& z.requests@.take(n as int)=~=self.requests@
            &&& z==(Summary{requests:z.requests,effects:z.effects,..self})
            &&& match r.key {
                MemberKey::Named(s,_)=>m.key matches Key::Fixed(Property::Field(id)) && t.spelling(id)==vstd::utf8::encode_utf8(s@),
                MemberKey::Computed(k,_)=>m.key==Key::Computed(k)
            }
            &&& m.base==r.object && m.receiver==recv.unwrap_or(m.base)
            &&& if m.port is Write {occupancy(m.part,r.access !is Delete)} else {m.part==Part::Data}
            &&& m.port==match r.access {
                Access::Read|Access::ReflectGet(_)=>Port::Read(n),
                Access::Delete=>Port::Write(next),
                Access::Update{..}=>Port::Write(n),
                _=>Port::Write(a),
            }
            &&& z.effects@==(match r.access {
                Access::Delete=>xs.push(flag).push(Effect::Literal(next,Value{ty:Ty::VOID,origin:Provenance::Missing})),
                Access::ReflectSet(..)=>xs.push(flag),
                Access::Update{op,prefix,..}=>xs.push(Effect::Access(Member{port:Port::Read(next),..m}))
                    .push(Effect::Compute(Expression::Update(if *op is Add {UpdateOp::Increment} else {UpdateOp::Decrement},prefix,next),n)),
                _=>xs,
            }).push(Effect::Access(m))
        }
    }
}
}
