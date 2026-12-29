verus! {
impl Branch {
    pub(super) closed spec fn preserves(self,c:Capture,escaped:bool,q:Option<capture::Instruction<()>>)->bool {
        let head=match self {Branch::Loop(k)|Branch::Advance(k)=>k,_=>None};
        let edge=if self is Loop {Edge::First(head.unwrap())} else {Edge::Back(head.unwrap())};
        &&& q.is_some()==(head matches Some(k) && c.scope==capture::Scope::Iteration(k))
        &&& q matches Some(i) ==> i==c.command(capture::Access::Cross(edge),escaped)
            && i.op==capture::Operation::Carry(c.home(false))
    }
}
impl FramePlan {
    pub(super) open spec fn aligned(self,d:&Dispatch)->bool {
        let i=self.owner.0 as int;
        &&& i<d.frames.items@.len() && self.first==d.frames.offset(d.code@,i)
        &&& d.summary(i).requests@.len()==self.registers@.len()
        &&& forall |j:int| 0<=j<self.registers@.len() ==> (#[trigger] self.registers@[j]).addressing.valid()
    }
}
impl<'a> Instructions<'a> {
    pub(super) closed spec fn starts(self,d:&Dispatch,p:&FramePlan)->bool {
        let i=p.owner.0 as int;
        &&& self.pc==0 && self.types==d.types && self.plan==p && *self.source==d.summary(i)
        &&& forall |j:int| 0<=j<self.source.calls@.len() ==> #[trigger] self.targets@[j]==d.frames.target(d.code@,i,j)
    }
    pub(super) closed spec fn valid(self)->bool {
        &&& self.pc<=self.source.effects@.len() && self.source.defined()
        &&& self.source.calls@.len()==self.targets@.len()
        &&& self.plan.registers@.len()==self.source.requests@.len()
        &&& forall |j:int| 0<=j<self.plan.registers@.len() ==> (#[trigger] self.plan.registers@[j]).addressing.valid()
    }
    pub(super) closed spec fn advances<L:Layouts>(self,z:Self,l:L,out:Option<(u32,Instruction<'a>)>)->bool {
        &&& z==(Instructions{pc:z.pc,..self})
        &&& match out {
            None=>self.pc==self.source.effects@.len() && z.pc==self.pc,
            Some((i,op))=>i==self.pc && z.pc==i+1 && match op {
                Effect::Access(q)=>self.source.effects@[i as int] matches Effect::Access(m) && self.plan.addresses(m,q),
                Effect::Invoke((call,target))=>self.source.effects@[i as int] matches Effect::Invoke(j) &&
                    *call==self.source.calls@[j as int] && target==self.targets@[j as int],
                Effect::Control(b)=>self.source.effects@[i as int]==Effect::Control(b),
                Effect::Copy(r,p)=>{
                    let e=self.source.effects@[i as int];
                    let b=self.plan.owner;
                    &&& e==Effect::Copy(r,p.place)
                    &&& e.produces(b,i as int,crate::fact::Fact::Consume(b.at(r),crate::fact::Use::Copy((b.env())(p.place))))
                    &&& p.movement.preserves(l,self.types.registers,p.packing)
                    &&& p.movement.source==self.plan.registers@[r as int].site.storage
                    &&& p.movement.target==match p.place {
                        Place::Local(k)=>self.plan.registers@[k as int].site.storage,
                        Place::Result=>self.plan.result.storage,
                        Place::Exception=>self.types.registers.exception,
                        _=>self.types.registers.dynamic,
                    }
                },
                Effect::Module(k,p)=>self.source.effects@[i as int]==Effect::Module(k,p),
                Effect::Compute(e,r)=>self.source.effects@[i as int]==Effect::Compute(e,r),
                Effect::Advance(op,x,y)=>self.source.effects@[i as int]==Effect::Advance(op,x,y),
                Effect::Literal(r,v)=>self.source.effects@[i as int]==Effect::Literal(r,v),
                Effect::Allocate(r,t)=>self.source.effects@[i as int]==Effect::Allocate(r,t),
            }
        }
    }
}
}
