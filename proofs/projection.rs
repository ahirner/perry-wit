verus! {
use crate::{Part,InstanceId,Primitive,TyKind,fact::{Fact,Facts,Use,closed,interaction}};
pub(super) closed spec fn initializers(r:Register,fields:Seq<crate::ObjectProp>,values:Seq<Register>)->Seq<Effect> {
    Seq::new(fields.len(),|i:int| Effect::Access(Member{base:r,receiver:r,key:Key::Fixed(Property::Field(fields[i].name)),edit:Edit::Data(Port::Write(values[i]))}))
}
impl Summary {
    /// An edit preserves every component outside the declared outputs.
    pub(super) open spec fn writes(self,z:Summary,requests:Seq<Ty>,effects:Seq<Effect>)->bool {
        z==(Summary{requests:z.requests,effects:z.effects,..self}) && z.requests@==requests && z.effects@==effects
    }
    pub(super) open spec fn appended(self,z:Summary,r:Option<Register>,effects:Seq<Effect>)->bool {
        match r {
            Some(i)=>i==self.requests@.len() && self.writes(z,self.requests@.push(Ty::OPEN),effects),
            None=>z.requests==self.requests && self.writes(z,self.requests@,effects),
        }
    }
    pub(super) open spec fn emits(self,z:Summary,r:Option<Register>,e:Effect)->bool {
        self.appended(z,r,self.effects@.push(e))
    }
    pub(super) closed spec fn resolves_property(self,z:Summary,t:&TypeTable,action:Resolution,r:(Register,Register))->bool {
        let (raw,callback)=r;
        let setter=action is Write;
        &&& raw==self.requests@.len() && callback==raw+1
        &&& exists |key| #[trigger] t.spelling(key)==vstd::utf8::encode_utf8(if setter {"set"@} else {"get"@}) && self.writes(z,
            self.requests@.push(Ty::OPEN).push(Ty::OPEN),
            self.effects@.push(Effect::Compute(Expression::Property(action),raw))
                .push(Effect::Compute(Expression::Property(Resolution::Extract(raw,key,setter)),callback)))
    }

    pub(super) closed spec fn test_bound(self,t:&TypeTable)->Option<crate::arithmetic::Limit> {
        use crate::arithmetic::{Bound,Limit};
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
    let n=property(t,k);
    let a=Port::Write(w);
    identity(x) matches Some(o) ==> {
        let field=if present {Selector::Member(Part::Data,n)}else{Selector::Absent(n)};
        let edit=Fact::Site(Site{group,object:o,property:field,port:a});
        &&& delivery(t,Use::Select(group,Key::Fixed(n),p,a),x,edit)
        &&& delivery(t,Use::Name(group,o,p,a),k,edit)
    }
}
spec fn occupancy(p:Part,present:bool)->bool {
    forall |t:&TypeTable,x:Value,k:Value,w:crate::Slot,group:u32| #[trigger] at(t,p,x,k,w,present,group)
}
spec fn missing(n:Register)->Effect {
    Effect::Compute(Expression::Constant(Value{ty:Ty::VOID,origin:Provenance::Missing}),n)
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
}
spec fn expands(effects:Seq<Effect>,requests:Seq<Ty>,z:Summary,a:Register,b:Register,mode:Extent)->bool {
        let r=requests.len() as Register;
        let append=Effect::Access(Member{base:b,receiver:b,key:Key::Fixed(Property::Element),edit:Edit::Sequence(Sequence::Append,r)});
        &&& z.effects@==effects.push(visit(a,mode,r)).push(append).push(Effect::Control(Branch::End))
        &&& z.requests@==requests.push(Ty::OPEN)
        &&& forall |ok:bool,entry:nat,live:nat,i:nat| #[trigger] mode.permits_next(ok,entry,live,i)
            == if mode is Snapshot {Some(i<entry)} else if ok {Some(i<live)} else {None}
}
impl Summary {
    pub(super) closed spec fn spreads(self,z:Self,a:Register,b:Register,mode:Extent)->bool {
        expands(self.effects@,self.requests@,z,a,b,mode)
    }
    pub(super) closed spec fn element_at(self,z:Self,list:Register,key:Property,item:&ArrayElement,input:Option<Register>)->bool {
        let hole=item is Hole;
        let n=self.requests@.len() as Register;
        let step=if hole {Sequence::Hole}else{Sequence::Append};
        let edit=Edit::Sequence(step,if hole {n} else {input.unwrap()});
        let prefix=if hole {self.effects@.push(missing(n))} else {self.effects@};
        &&& item !is Spread && edit.port()==Port::Write(if hole {n} else {input.unwrap()})
        &&& edit.sequence()==Some(step) && edit.status() is None && occupancy(edit.part(),!hole)
        &&& self.appended(z,if hole {Some(n)} else {None},prefix.push(Effect::Access(Member{base:list,receiver:list,key:Key::Fixed(key),edit})))
    }
    pub(super) closed spec fn supplies(self,z:Self,a:Seq<Register>,b:Seq<Register>,prior:Option<Register>,tail:Option<Register>,x:Register,spread:bool,ty:Ty)->bool {
        &&& b==if !spread && prior is None {a.push(x)} else {a}
        &&& if spread {
            let r=self.requests@.len() as Register;
            tail==Some(prior.unwrap_or(r)) && match prior {
                Some(dst)=>self.spreads(z,x,dst,Extent::Live),
                None=>expands(self.effects@.push(Effect::Allocate(r,ty)),self.requests@.push(Ty::OPEN),z,x,r,Extent::Live),
            }
        } else {
            prior==tail && match tail {
                None=>z==self,
                Some(dst)=>z.effects@==self.effects@.push(Effect::Access(Member{base:dst,receiver:dst,key:Key::Fixed(Property::Element),edit:Edit::Sequence(Sequence::Append,x)})),
            }
        }
    }

    pub(super) open spec fn advances(self,z:Self,requests:Seq<Ty>,x:Register,op:UpdateOp,p:(Register,Register),commit:bool)->bool {
        let es=self.effects@.push(Effect::Compute(Expression::Update(op,x,p.0),p.1));
        p.0==requests.len() && p.1==p.0+1 && self.writes(z,requests.push(Ty::OPEN).push(Ty::OPEN),
            if commit {es.push(Effect::Copy(p.1,Place::Local(x)))} else {es})
    }
    pub(super) closed spec fn projects(self,z:Self,r:Reference<Register>,t:&TypeTable,out:Register)->bool {
        let base=r.object;
        let slots=self.requests@;
        let n=slots.len() as Register;
        let first=slots.push(Ty::OPEN);
        let es=self.effects@;
        z.effects@.last() matches Effect::Access(m) && {
            let at=|edit|Effect::Access(Member{base,receiver:base,key:m.key,edit});
            let (requests,prefix,receiver,edit,value)=match r.access {
                Access::Read=>(first,es,base,Edit::Data(Port::Read(n)),n),
                Access::Has=>(first,es,base,Edit::Has(n),n),
                Access::Assign(v)=>(slots,es,base,Edit::Data(Port::Write(v)),v),
                Access::ReflectGet(x)=>(first,es,x.unwrap_or(base),Edit::ReflectGet(n),n),
                Access::ReflectSet(v,x)=>(first,es,x.unwrap_or(base),Edit::ReflectSet(v,n),n),
                Access::Delete=>{
                    let absent=(n+1) as Register;
                    (first.push(Ty::OPEN),es.push(missing(absent)),base,Edit::Delete(absent,n),n)
                },
                Access::Update{op,prefix,..}=>{
                    let old=(n+1) as Register;
                    let new=(n+2) as Register;
                    let step=if *op is Add {UpdateOp::Increment} else {UpdateOp::Decrement};
                    let trace=es.push(at(Edit::Data(Port::Read(n)))).push(Effect::Compute(Expression::Update(step,n,old),new));
                    (first.push(Ty::OPEN).push(Ty::OPEN),trace,base,Edit::Data(Port::Write(new)),if prefix {new} else {old})
                },
            };
            &&& out==value && self.writes(z,requests,prefix.push(Effect::Access(Member{base,receiver,key:m.key,edit})))
            &&& match r.key {
                MemberKey::Named(s,_)=>m.key matches Key::Fixed(Property::Field(id)) && t.spelling(id)==vstd::utf8::encode_utf8(s@),
                MemberKey::Computed(k,_)=>m.key==Key::Computed(k),
            }
            &&& match edit.port() {
                Port::Write(w)=>occupancy(edit.part(),r.access !is Delete) &&
                    (r.access matches Access::Update{prefix,..} ==> w==n+2 && prefix==(out==w)),
                Port::Read(k)=>k==n && if r.access is Has {
                    edit.part().selector(Property::Any)==Selector::Has(Property::Any)
                } else {edit.part()==Part::Data},
            }
            &&& (edit.port() is Read)==matches!(r.access,Access::Has|Access::Read|Access::ReflectGet(_))
        }
    }
}
}
