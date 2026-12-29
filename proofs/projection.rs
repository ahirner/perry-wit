verus! {
use crate::{Part,InstanceId,Primitive,TyKind,fact::{Fact,Datum,Facts,Use,closed,interaction}};
use crate::agenda::numeric;
pub(super) closed spec fn initializers(r:Register,fields:Seq<crate::ObjectProp>,values:Seq<Register>)->Seq<Effect> {
    Seq::new(fields.len(),|i:int| Effect::Access(Member{base:r,receiver:r,key:Key::Fixed(Property::Field(fields[i].name)),edit:Edit::Data(Port::Write(values[i]))}))
}
impl Summary {
    pub(super) closed spec fn test_bound(self,t:&TypeTable)->Option<crate::body::Limit> {
        use crate::body::{Bound,Limit};
        let es=self.effects@;
        match es.last() { Effect::Compute(Expression::Compare(crate::ir::CompareOp::Lt,_,r),_) if es.len()>0 => {
            match es[es.len()-2] {
                Effect::Access(Member{base,key:Key::Fixed(Property::Field(n)),edit:Edit::Data(Port::Read(dst)),..})
                    if es.len()>1 && dst==r && t.spelling(n)==b"length"@ => Some(Limit(Bound::Length,base)),
                _ => Some(Limit(Bound::Value,r)),
            }
        }, _=>None }
    }
}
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
spec fn reports(r:Reference<Register>)->bool {
    r.access is ReflectSet || r.access is Delete
}
/// Iteration visits holes as present undefined values. An elision just advances the length.
spec fn append(item:&ArrayElement,x:Option<Register>,prefix:Seq<Option<int>>,
    value:spec_fn(Register)->int,items:spec_fn(Register)->Seq<Option<int>>,undefined:int)->Seq<Option<int>> {
    match item {
        ArrayElement::Hole=>prefix.push(None),
        ArrayElement::Expr(_)=>prefix.push(Some(value(x.unwrap()))),
        ArrayElement::Spread(_)=>prefix+items(x.unwrap()).map_values(|v:Option<int>|Some(v.unwrap_or(undefined))),
    }
}
spec fn suffix(prefix:Seq<Option<int>>,source:Seq<Option<int>>,s:Seq<Option<int>>,u:int)->bool {
    &&& s.take(prefix.len() as int)==prefix && s.len()==prefix.len()+source.len()
    &&& forall |j:int| 0<=j<source.len() ==> #[trigger] s.take(prefix.len()+j+1)==s.take(prefix.len()+j).push(Some(source[j].unwrap_or(u)))
}
pub(super) closed spec fn all_prefixes(a:&ArrayElement,x:Option<Register>)->bool {
    forall |p:Seq<Option<int>>,v:spec_fn(Register)->int,xs:spec_fn(Register)->Seq<Option<int>>,u:int|
        suffix(p,xs(x.unwrap()),#[trigger] append(a,x,p,v,xs,u),u)
}
proof fn spread_steps(a:&ArrayElement,x:Option<Register>)
    requires a is Spread, x is Some
    ensures all_prefixes(a,x)
{
    assert forall |p:Seq<Option<int>>,v:spec_fn(Register)->int,xs:spec_fn(Register)->Seq<Option<int>>,u:int|
        suffix(p,xs(x.unwrap()),#[trigger] append(a,x,p,v,xs,u),u) by {
        let s=append(a,x,p,v,xs,u);
        assert(s.take(p.len() as int)=~=p);
        assert forall |j:int| 0<=j<xs(x.unwrap()).len() implies #[trigger] s.take(p.len()+j+1)==s.take(p.len()+j).push(Some(xs(x.unwrap())[j].unwrap_or(u))) by {
            s.lemma_take_succ_push(p.len()+j);
        }
    }
}
impl Summary {
    /// An issued edit determines the entire suffix for any evaluated operands.
    pub(super) closed spec fn contribution(self,list:Register,item:&ArrayElement,input:Option<Register>)->bool {
        forall |p:Summary,q:Summary,other:Register,k:Property,a:&ArrayElement,y:Option<Register>,b:InstanceId,c:crate::root::MemberInstruction|
            #[trigger] p.element_at(q,other,k,a,y) && #[trigger] self.issues(b,c) && #[trigger] q.issues(b,c)
            ==> list==other && forall |prefix:Seq<Option<int>>,v:spec_fn(Register)->int,xs:spec_fn(Register)->Seq<Option<int>>,u:int|
                #[trigger] append(item,input,prefix,v,xs,u)==append(a,y,prefix,v,xs,u)
    }

    spec fn issues(self,b:InstanceId,instruction:crate::root::MemberInstruction)->bool {
        self.effects@.last() matches Effect::Access(m) && m.resolves(b,instruction.reference)
    }
    /// The bound instruction identifies the response and its destination. A
    /// status cannot be supplied by a literal independently of the write.
    pub(super) closed spec fn responds(self,z:Self,r:Reference<Register>,out:Register)->bool {
        reports(r) ==> {
            &&& forall |i:int| self.effects@.len()<=i<z.effects@.len() ==>
                (#[trigger] z.effects@[i] matches Effect::Literal(dst,_) ==> dst!=out)
            &&& forall |p:Summary,q:Summary,a:Reference<Register>,t:&TypeTable,y:Register,b:InstanceId,c:crate::root::MemberInstruction|
                #[trigger] p.projects(q,a,t,y) && #[trigger] z.issues(b,c) && #[trigger] q.issues(b,c)
                ==> reports(a) && (r.access is Delete)==(a.access is Delete) && out==y
        }
    }

    pub(super) closed spec fn element_at(self,z:Self,list:Register,key:Property,item:&ArrayElement,input:Option<Register>)->bool {
        let n=self.requests@.len() as Register;
        let vacant=item is Hole;
        !(item is Spread) && (z.effects@.last() matches Effect::Access(m) && {
            &&& m.base==list && m.receiver==list && m.key==Key::Fixed(key)
            &&& m.edit.port()==Port::Write(if vacant {n} else {input.unwrap()})
            &&& m.edit.sequence()==Some(match item {
                ArrayElement::Hole=>Sequence::Hole, _=>Sequence::Append
            })
            &&& m.edit.status() is None && occupancy(m.edit.part(),!vacant)
            &&& if vacant {
                z.effects@==self.effects@.push(Effect::Literal(n,Value{ty:Ty::VOID,origin:Provenance::Missing})).push(Effect::Access(m))
            } else {z.effects@==self.effects@.push(Effect::Access(m))}
        })
    }

    pub(super) closed spec fn supplies(self,z:Self,a:Seq<Register>,b:Seq<Register>,old_tail:Option<Register>,tail:Option<Register>,x:Register,spread:bool)->bool {
        use crate::body::ArgumentPart::{Start,Spread};
        &&& tail.is_some()==(old_tail.is_some() || spread)
        &&& old_tail is Some ==> old_tail==tail
        &&& b==if tail is None {a.push(x)} else {a}
        &&& match tail {
            None=>z==self,
            Some(dst)=>z.effects@.last() matches Effect::Gather(part,y,k) && {
                &&& z.effects@==self.effects@.push(Effect::Gather(part,x,dst))
                &&& (part==Start)==old_tail.is_none() && spread==(part==Start || part==Spread)
                &&& old_tail is None ==> dst==self.requests@.len() && z.requests@==self.requests@.push(Ty::OPEN)
            },
        }
    }

    pub(super) open spec fn advances(self,z:Self,x:Register,op:UpdateOp,p:(Register,Register),commit:bool)->bool {
        &&& p.0==self.requests@.len() && p.1==p.0+1
        &&& z==(Summary{requests:z.requests,effects:z.effects,..self})
        &&& z.requests@==self.requests@.push(Ty::OPEN).push(Ty::OPEN)
        &&& {let es=self.effects@.push(Effect::Compute(Expression::Numeric(x),p.0)).push(Effect::Advance(op,p.0,p.1));
            z.effects@==if commit {es.push(Effect::Copy(p.1,Place::Local(x)))} else {es}}
    }
    pub(super) open spec fn increments(self,z:Self,x:Register,op:UpdateOp,p:(Register,Register))->bool {
        &&& self.advances(z,x,op,p,true)
        &&& z.effects@.len()>0 && z.effects@.last()==Effect::Copy(p.1,Place::Local(x))
        &&& z.updates(x,p.1)
    }
    proof fn numeric_readback(self,i:int,dst:Register,step:UpdateOp,old:Register,new:Register)
        requires 0<=i,i+3==self.effects@.len(),
            self.effects@[i]==Effect::Compute(Expression::Numeric(dst),old),
            self.effects@[i+1]==Effect::Advance(step,old,new),
            self.effects@[i+2]==Effect::Copy(new,Place::Local(dst)),
        ensures self.updates(dst,new)
    {
        assert forall |b:InstanceId,z:Facts,t:&TypeTable| #[trigger] self.instantiated(b,self.effects@.len(),z) && #[trigger] closed(t,z)
            implies preserves(b,z,t,dst,new) by {
            let read=b.at(dst);
            let out=b.at(new);
            let send=Fact::Consume(out,Use::Copy(read));
            let op=Fact::Consume(read,Use::Unary(crate::arithmetic::Apply::Numeric,b.at(old)));
            let next=Fact::Consume(b.at(old),Use::Copy(out));
            assert(self.effects@[i].produces(b,i,op));
            assert(self.effects@[i+1].produces(b,i+1,next));
            assert(self.effects@[i+2].produces(b,i+2,send));
            assert forall |d:Datum| #[trigger] z.contains(Fact::Publish(out,d)) && d is Value implies z.contains(Fact::Publish(read,d))
                by {assert(interaction(t,Fact::Publish(out,d),send,Fact::Publish(read,d)));}
            assert forall |v:Value| #[trigger] z.contains(Fact::Publish(read,Datum::Value(v))) implies
                z.contains(Fact::Publish(out,numeric(t.form(v.ty)))) by {
                let d=numeric(t.form(v.ty));
                let w=Fact::Publish(b.at(old),d);
                assert(interaction(t,Fact::Publish(read,Datum::Value(v)),op,w));
                assert(interaction(t,w,next,Fact::Publish(out,d)));
            }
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
        let written=(n+2) as Register;
        let a=match r.access {Access::Assign(v)|Access::ReflectSet(v,_)=>v,_=>n};
        let recv=match r.access {Access::ReflectGet(x)|Access::ReflectSet(_,x)=>x,_=>None};
        let xs=self.effects@;
        z.effects@.last() matches Effect::Access(m) && {
            &&& r.access matches Access::Update{prefix,..} ==> (m.edit.port() matches Port::Write(written) && (prefix==(out==written)))
            &&& out==match r.access {
                Access::Assign(_)=>a,Access::Update{prefix,..}=>if prefix {written} else {next},_=>n,
            }
            &&& z.requests@.len()==n+(r.access !is Assign) as int+(r.access is Delete) as int+2*(r.access is Update) as int
            &&& z.requests@.take(n as int)=~=self.requests@
            &&& z==(Summary{requests:z.requests,effects:z.effects,..self})
            &&& match r.key {
                MemberKey::Named(s,_)=>m.key matches Key::Fixed(Property::Field(id)) && t.spelling(id)==vstd::utf8::encode_utf8(s@),
                MemberKey::Computed(k,_)=>m.key==Key::Computed(k)
            }
            &&& m.base==r.object && m.receiver==recv.unwrap_or(m.base)
            &&& if m.edit.port() is Write {occupancy(m.edit.part(),r.access !is Delete)} else if r.access is Has {m.edit.part().selector(Property::Any)==Selector::Has(Property::Any)} else {m.edit.part()==Part::Data}
            &&& m.edit.status()==if reports(r){Some(n)}else{None}
            &&& (m.edit is ReflectGet)==(r.access is ReflectGet) && (m.edit is Delete)==(r.access is Delete)
            &&& m.edit.port()==match r.access {
                Access::Has|Access::Read|Access::ReflectGet(_)=>Port::Read(n),
                Access::Delete=>Port::Write(next),
                Access::Update{..}=>Port::Write(written),
                _=>Port::Write(a),
            }
            &&& z.effects@==(match r.access {
                Access::Delete=>xs.push(Effect::Literal(next,Value{ty:Ty::VOID,origin:Provenance::Missing})),
                Access::Update{op,..}=>xs.push(Effect::Access(Member{edit:Edit::Data(Port::Read(n)),..m}))
                    .push(Effect::Compute(Expression::Numeric(n),next))
                    .push(Effect::Advance(if *op is Add {UpdateOp::Increment} else {UpdateOp::Decrement},next,written)),
                _=>xs,
            }).push(Effect::Access(m))
        }
    }
}
}
