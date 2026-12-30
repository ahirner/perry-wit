verus! {
use crate::relation::LOCAL_LIMIT;
impl Summary {
    pub(super) open spec fn defined(self)->bool {
        &&& self.effects@.len()<=crate::relation::INPUT_BASE
        &&& forall |i:int| 0<=i<self.links@.len() ==> (#[trigger] self.links@[i]).local<LOCAL_LIMIT
        &&& forall |i:int| 0<=i<self.calls@.len() ==> (#[trigger] self.calls@[i]).result<LOCAL_LIMIT
        &&& forall |i:int| 0<=i<self.effects@.len() ==> (#[trigger] self.effects@[i] matches Effect::Allocate(r,_) ==> r<LOCAL_LIMIT)
    }
}

use crate::{member::{Access,Object,Reference},property::Selector};
spec fn select(group:u32,r:Reference) -> Fact {
    let a=r.edit.action();
    match (a.part,a.port) {
        (Part::Presence,Port::Read(i))=>Fact::Publish(i,Value::scalar(crate::Ty::BOOLEAN)),
        (p,op)=>Fact::Consume(r.storage(),Use::Select(if op is Write {group} else {0},r.key,p,op))
    }
}


spec fn extend(p:Seq<Fact>,extra:Option<Fact>)->Seq<Fact> {
    match extra {Some(f)=>p.push(f),None=>p}
}
impl Effect {
    spec fn batch(self,b:InstanceId,i:int,group:u32)->Seq<Fact> {
        use crate::body::Suspension;
        use Expression::*;
        use Fact::*;
        let id=OriginId((b.0,i as u32));
        let at=|r|b.at(r);
        match self {
            Effect::Control(crate::body::Branch::Protect(r))=>seq![Publish(at(r),Value::dynamic(Provenance::Open))],
            Effect::Control(_)|Effect::Invoke(_)|Effect::CheckBinding(_)=>seq![],
            Effect::Resume(x,s,r) if s is Await || s is Forward=>{
                let h=match s {Suspension::Await(h)=>h,_=>None};
                seq![Consume(at(x),Use::Resume(Selector::Rejected,b.address(Place::Exception(h)))),
                    Consume(at(x),Use::Resume(Selector::Fulfilled,at(r)))]
            },
            Effect::Resume(x,s,r)=>{
                let property=if s is Reject {Selector::Rejected} else {Selector::Fulfilled};
                seq![Site(Access{group:0,object:Object::Local(id),port:Port::Write(at(x)),property}),
                    if s is Resolve {Consume(at(x),Use::Resolve(id,at(r)))}
                    else {Publish(at(r),Value{ty:Ty::PENDING,origin:Provenance::Object(id)})}]
            },
            Effect::Callable(x,y,test)=>seq![Consume(at(x),Use::Callable(at(y),test))],
            Effect::Compute(e,r)=>{
                let p=match e {
                    Property(Resolution::Write(x,k,v,receiver))=>{
                        let key=Key::Computed(at(k));
                        let write=|part,w|Consume(at(receiver.unwrap_or(x)),Use::Select(group,key,part,Port::Write(w)));
                        seq![write(Part::Data,at(v)),write(Part::Gap,UNDEFINED)]
                    },
                    _=>seq![],
                };
                extend(p,e.companion(b,group,r)).push(e.calculate(b,r,id))
            },
            Effect::Copy(x,y)=>{
                let out=b.address(y);
                let any=Key::Fixed(crate::property::Property::Any);
                let p=if y is Outside {
                    seq![Consume(out,Use::Select(0,any,Part::Data,Port::Read(out))),
                        Consume(out,Use::Select(group,any,Part::Retained,Port::Write(UNDEFINED)))]
                }else{seq![]};
                p.push(Consume(at(x),Use::Copy(out)))
            },
            Effect::Allocate(r,ty)=>{
                let origin=if group==0 && b.0>0 {OriginId((b.0,(crate::relation::INPUT_BASE+r) as u32))}else{id};
                seq![Publish(at(r),Value{ty,origin:Provenance::Object(origin)})]
            },
            Effect::Access(m)=>{
                let r=m.bind(b);
                let status=match r.edit.action().status {
                    Some(x)=>seq![Publish(x,Value::scalar(Ty::BOOLEAN))],
                    None=>seq![],
                };
                extend(status,r.companion(group)).push(select(group,r))
            },
        }
    }
}
impl Link {
    pub(super) open spec fn location(self,b:InstanceId)->Slot {
        match self.address {Address::Module(id)=>Slot((id,u32::MAX)),_=>b.at((LOCAL_LIMIT+self.local) as u32)}
    }
    spec fn edges(self,b:InstanceId,w:OriginId)->Seq<Fact> {
        use Fact::*;
        let c=self.location(b);
        let x=b.at(self.local);
        let select=|s,id,p| Consume(s,Use::Select(w.0.0,Key::Capture(id),Part::Data,p));
        let rw=|p:Seq<Fact>,r,f| {
            let q=if self.read { p.push(r) } else {p};
            if self.write { q.push(f) } else {q}
        };
        match self.address {
            Address::Module(id)=>{
                let site=|o,p| Site(Access{group:0,object:Object::Local(o),property:Selector::Capture(crate::LocalIdx(id)),port:p});
                rw(seq![site(OriginId::module(0),Port::Read(c))],Consume(c,Use::Copy(x)),site(w,Port::Write(x)))
            },
            Address::Captured(k,id)|Address::Enclose(k,id,_)=>{
                let init=if self.address matches Address::Enclose(_,_,false) {
                    seq![Publish(c,Value::dynamic(Provenance::Object(OriginId(c.0))))]
                } else {seq![]};
                let p=if self.address is Captured {Port::Read(c)} else {Port::Write(c)};
                rw(init.push(select(b.at(k),id,p)), select(c,id,Port::Read(x)),select(c,id,Port::Write(x)))
            },
        }
    }
}

impl Summary {
    spec fn prefix(self,b:InstanceId,w:OriginId,i:int,j:int)->Seq<Fact> decreases i+j {
        if i<0 || j<0 {seq![]}
        else if j>0 {
            self.prefix(b,w,i,j-1)+self.links@[j-1].edges(b,w)
        } else if i>0 {
            self.prefix(b,w,i-1,0)+self.effects@[i-1].batch(b,i-1,w.0.0)
        } else {seq![]}
    }
    pub(super) closed spec fn seeds(self,b:InstanceId,w:OriginId)->Seq<Fact> {
        self.prefix(b,w,self.effects@.len() as int,self.links@.len() as int)
    }
}
}
