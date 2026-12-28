verus! {
use crate::sharing;
type Code=Seq<Summary>;
impl Kernel {
    pub(super) closed spec fn boundary(self)->u32 {self.boundary}
    pub(super) closed spec fn can_enter(self)->bool { self.contracts@.len()==self.frames.items@.len()<=u32::MAX }
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        &&& self.frames.roots() && self.can_enter() && self.rows.start(t)
        &&& self.frames.known(c) && sharing::defined(c) && c.len()<=u32::MAX+1
        &&& forall |i:int| 0<=i<c.len() ==> (#[trigger] c[i]).defined()
    }
    #[verifier::opaque]
    spec fn run(self,z:Self,code:&[Summary],t:&TypeTable,q:Agenda,w:Transfer,free:Seq<bool>,out:Option<Closure>)->bool {
        let d=Dispatch{frames:&z.frames,contracts:&self.contracts,types:t,code};
        &&& self.frames.exact(z.frames,code@) && d.ready() && z.agenda.size()==0
        &&& d.submitted(self.agenda,q) && self.rows.saturated(w,q,t)
        &&& out matches Some(Closure::Specialized(xs)) && w.handoff(z.rows,self.contracts@,t,free,xs@)
    }
    pub(super) closed spec fn completed(self,z:Self,c:&[Summary],t:&TypeTable,free:Seq<bool>,out:Option<Closure>)->bool {
        &&& self.frames.bounded(z.frames,c@) && z.boundary==self.boundary && z.contracts==self.contracts
        &&& if z.frames.guarded {
            out==Some(Closure::Guarded) && self.frames.exhausted(z.frames,c@) && self.agenda==z.agenda && self.rows==z.rows
        } else {
            exists |q:Agenda,w:Transfer| #[trigger] self.run(z,c,t,q,w,free,out)
        }
    }

    pub(super) closed spec fn introduced(self,z:Self,template:TemplateId,contract:Option<Contract>,i:InstanceId)->bool {
        &&& z==(Kernel{frames:z.frames,contracts:z.contracts,..self}) && i.0==self.frames.items@.len()
        &&& z.contracts@==self.contracts@.push(contract)
        &&& z.frames.items@==self.frames.items@.push(template) && z.frames.targets==self.frames.targets
    }
}
}
