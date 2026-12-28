verus! {
use crate::{Idx,agenda::within,sharing};
type Code=Seq<Option<Summary>>;
type Stages=Seq<(Transfer,Agenda)>;
impl Kernel {
    spec fn summary(self,c:Code,i:int)->Summary {
        c[self.frames.items@[i].template.index() as int]->Some_0
    }
    spec fn bound(self,c:Code)->bool {
        &&& self.registers@.len()<=self.frames.items@.len()
        &&& forall |i:int| 0<=i<self.registers@.len() ==> {
            let b=#[trigger] self.registers@[i];
            b.places@.len()==self.summary(c,i).size && within(&b,self.rows.size())
        }
    }
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        &&& self.room() && self.bound(c) && self.frames.roots() && self.rows.start(self.agenda,t) && self.rows.can_row()
        &&& self.frames.known(c) && sharing::defined(c) && c.len()<=u32::MAX+1
        &&& forall |i:int| 0<=i<c.len() ==> (#[trigger] c[i] matches Some(b) ==> b.defined())
    }
    spec fn activated(self,z:Self,c:Code,t:&TypeTable,h:Stages)->bool {
        let n=self.registers@.len();
        &&& self.frames.exact(z.frames,c)
        &&& n<=z.registers@.len() && h.len()+n==z.registers@.len()+1
        &&& h[0]==(self.rows,self.agenda) && h.last()==(z.rows,z.agenda)
        &&& forall |i:int| 0<=i<n ==> #[trigger] z.registers@[i]==self.registers@[i]
        &&& forall |i:int| n<=i<z.registers@.len() ==> {
            let (g,q)=h[i-n];
            let (v,r)=h[i-n+1];
            g.installed(v,q,r,&z.summary(c,i),#[trigger] z.registers@[i],t)
        }
    }
    spec fn run(self,z:Self,code:&IdxVec<TemplateId,Option<Summary>>,t:&TypeTable,a:Self,h:Stages,g:Transfer,u:InventoryId)->bool {
        let d=Dispatch{frames:&a.frames,registers:&a.registers,code,undefined:u};
        &&& self.activated(a,code@,t,h) && a.registers==z.registers && a.frames==z.frames
        &&& a.rows.allocated(g,u) && d.ready() && z.agenda.size()==0
        &&& g.executed(z.rows,a.agenda,d,t)
    }
    pub(super) closed spec fn completed(self,z:Self,c:&IdxVec<TemplateId,Option<Summary>>,t:&TypeTable,out:Option<Closure>)->bool {
        &&& self.frames.bounded(z.frames,c@)
        &&& match out {
            None=>false,
            Some(Closure::Guarded)=> self.frames.exhausted(z.frames,c@) || (exists |h:Stages| #[trigger] self.activated(z,c@,t,h)
                && z.registers@.len()<z.frames.items@.len() && !z.rows.room_for(&z.summary(c@,z.registers@.len() as int))),
            Some(Closure::Specialized)=>exists |a:Self,h:Stages,g:Transfer,u:InventoryId| #[trigger] self.run(z,c,t,a,h,g,u)
        }
    }

    pub(super) closed spec fn room(self)->bool {self.frames.items@.len()==self.registers@.len()<=u32::MAX}
    pub(super) closed spec fn introduced(self,z:Self,template:TemplateId,s:&Summary,t:&TypeTable,id:Option<InstanceId>)->bool {
        match id {
            None=> !self.rows.room_for(s) && self==z,
            Some(i)=>{
                let b=z.registers@.last();
                &&& i.index()==self.registers@.len()
                &&& z.registers@==self.registers@.push(b)
                &&& z.frames.items@==self.frames.items@.push(z.frames.items@.last())
                &&& z.frames.items@.last().template==template && z.frames.items@.last().calls@.len()==0
                &&& self.rows.installed(z.rows,self.agenda,z.agenda,s,b,t)
            }
        }
    }
}
}
