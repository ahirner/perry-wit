verus! {
use crate::{Part,InstanceId,Primitive,TyKind,fact::{Fact,Datum,Facts,Use,closed,interaction}};
pub(super) closed spec fn initializers(r:Register,fields:Seq<crate::ObjectProp>,values:Seq<Register>)->Seq<Effect> {
    Seq::new(fields.len(),|i:int| Effect::Access(Member{base:r,receiver:r,key:Key::Fixed(Property::Field(fields[i].name)),edit:Edit::Data(Port::Write(values[i]))}))
}
impl Summary {
    pub(super) closed spec fn resolves_property(self,z:Summary,t:&TypeTable,action:Resolution,r:(Register,Register))->bool {
        let (raw,callback)=r;
        &&& raw==self.requests@.len() && callback==raw+1 && z.requests@==self.requests@.push(Ty::OPEN).push(Ty::OPEN)
        &&& z.effects@.drop_last() =~= self.effects@.push(Effect::Compute(Expression::Property(action),raw))
        &&& match z.effects@.last(){
            Effect::Compute(Expression::Property(Resolution::Extract(slot,key,setter)),out)=>
                slot==raw && out==callback && (setter==(action is Write)) &&
                t.spelling(key)==vstd::utf8::encode_utf8(if action is Write {"set"@} else {"get"@}),
            _=>false,
        }
    }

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
use crate::{fact::delivery,member::{Access as Site,identity,property},property::Selector};
/// Both address forms must publish the same edit when they resolve to the same key.
spec fn at(t:&TypeTable,p:Part,x:Value,k:Value,w:crate::Slot,present:bool,group:u32)->bool {
    let n=property(k);
    let a=Port::Write(w);
    identity(x) matches Some(o) ==> {
        let field=if present {Selector::Member(Part::Data,n)}else{Selector::Absent(n)};
        let edit=Fact::Site(Site{group,object:o,property:field,port:a});
        &&& delivery(t,Use::Select(group,Key::Fixed(n),p,a),Datum::Value(x),edit)
        &&& delivery(t,Use::Name(group,o,p,a),Datum::Value(k),edit)
    }
}
spec fn occupancy(p:Part,present:bool)->bool {
    forall |t:&TypeTable,x:Value,k:Value,w:crate::Slot,group:u32| #[trigger] at(t,p,x,k,w,present,group)
}
pub(super) open spec fn visit(list:Register,mode:Extent,item:Register)->Effect {
    Effect::Access(Member{base:list,receiver:list,key:Key::Fixed(Property::Element),edit:Edit::Sequence(Sequence::Each(mode),item)})
}
impl Extent {
    /// None means TypeError. A full spread must observe exhaustion at the
    /// current position, including changes made by earlier element getters.
    spec fn permits_next(self,iterable:bool,initial:nat,current:nat,at:nat)->Option<bool> {
        if self.array_like() {Some(at<initial)} else if iterable {Some(at<current)} else {None}
    }
    spec fn collects(self)->bool {
        forall |ok:bool,entry:nat,live:nat,i:nat| #[trigger] self.permits_next(ok,entry,live,i)
            == if ok {Some(i<live)} else {None}
    }
}
spec fn expands(effects:Seq<Effect>,requests:Seq<Ty>,z:Summary,a:Register,b:Register)->bool {
        let r=requests.len() as Register;
        let append=Effect::Access(Member{base:b,receiver:b,key:Key::Fixed(Property::Element),edit:Edit::Sequence(Sequence::Append,r)});
        &&& match z.effects@[effects.len() as int] {
            Effect::Access(Member{edit:Edit::Sequence(Sequence::Each(mode),_),..})=>
                mode !is Resume && mode.collects() && z.effects@==effects.push(visit(a,mode,r)).push(append).push(Effect::Control(Branch::End)),
            _=>false,
        }
        &&& z.requests@==requests.push(Ty::OPEN)
}
impl Summary {
    pub(super) closed spec fn spreads(self,z:Self,a:Register,b:Register)->bool {
        expands(self.effects@,self.requests@,z,a,b)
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

    pub(super) closed spec fn supplies(self,z:Self,a:Seq<Register>,b:Seq<Register>,prior:Option<Register>,tail:Option<Register>,x:Register,spread:bool,ty:Ty)->bool {
        &&& b==if !spread && prior is None {a.push(x)} else {a}
        &&& if spread {
            let r=self.requests@.len() as Register;
            tail==Some(prior.unwrap_or(r)) && match prior {
                Some(dst)=>self.spreads(z,x,dst),
                None=>expands(self.effects@.push(Effect::Allocate(r,ty)),self.requests@.push(Ty::OPEN),z,x,r),
            }
        } else {
            prior==tail && match tail {
                None=>z==self,
                Some(dst)=>z.effects@==self.effects@.push(Effect::Access(Member{base:dst,receiver:dst,key:Key::Fixed(Property::Element),edit:Edit::Sequence(Sequence::Append,x)})),
            }
        }
    }

    pub(super) open spec fn advances(self,z:Self,x:Register,op:UpdateOp,p:(Register,Register),commit:bool)->bool {
        &&& p.0==self.requests@.len() && p.1==p.0+1
        &&& z==(Summary{requests:z.requests,effects:z.effects,..self})
        &&& z.requests@==self.requests@.push(Ty::OPEN).push(Ty::OPEN)
        &&& {let es=self.effects@.push(Effect::Compute(Expression::Update(op,x,p.0),p.1));
            z.effects@==if commit {es.push(Effect::Copy(p.1,Place::Local(x)))} else {es}}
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
            &&& m.edit==match r.access {
                Access::Read=>Edit::Data(Port::Read(n)),
                Access::Has=>Edit::Has(n),
                Access::ReflectGet(_)=>Edit::ReflectGet(n),
                Access::Delete=>Edit::Delete(next,n),
                Access::ReflectSet(v,_)=>Edit::ReflectSet(v,n),
                Access::Update{..}=>Edit::Data(Port::Write(written)),
                Access::Assign(v)=>Edit::Data(Port::Write(v)),
            }
            &&& z.effects@==(match r.access {
                Access::Delete=>xs.push(Effect::Literal(next,Value{ty:Ty::VOID,origin:Provenance::Missing})),
                Access::Update{op,..}=>xs.push(Effect::Access(Member{edit:Edit::Data(Port::Read(n)),..m}))
                    .push(Effect::Compute(Expression::Update(if *op is Add {UpdateOp::Increment} else {UpdateOp::Decrement},n,next),written)),
                _=>xs,
            }).push(Effect::Access(m))
        }
    }
}
}
