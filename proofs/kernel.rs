verus! {
use crate::sharing;
type Code=Seq<Option<Summary>>;
impl Kernel {
    pub(super) closed spec fn boundary(self)->u32 {self.boundary}
    pub(super) closed spec fn can_enter(self)->bool { self.frames.items@.len()<=u32::MAX }
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        &&& self.frames.roots() && self.frames.items@.len()<=u32::MAX && self.rows.start(t)
        &&& self.frames.known(c) && sharing::defined(c) && c.len()<=u32::MAX+1
        &&& forall |i:int| 0<=i<c.len() ==> (#[trigger] c[i] matches Some(b) ==> b.defined())
    }
    spec fn run(self,z:Self,code:&IdxVec<TemplateId,Option<Summary>>,t:&TypeTable,q:Agenda)->bool {
        let d=Dispatch{frames:&z.frames,code};
        &&& self.frames.exact(z.frames,code@) && d.ready() && z.agenda.size()==0
        &&& d.submitted(self.agenda,q) && self.rows.saturated(z.rows,q,t)
    }
    pub(super) closed spec fn completed(self,z:Self,c:&IdxVec<TemplateId,Option<Summary>>,t:&TypeTable,out:Option<Closure>)->bool {
        &&& self.frames.bounded(z.frames,c@) && z.boundary==self.boundary
        &&& match out {
            None=>false,
            Some(Closure::Guarded)=>self.frames.exhausted(z.frames,c@) && self.agenda==z.agenda && self.rows==z.rows,
            Some(Closure::Specialized)=>exists |q:Agenda| #[trigger] self.run(z,c,t,q)
        }
    }

    pub(super) closed spec fn introduced(self,z:Self,template:TemplateId,i:InstanceId)->bool {
        &&& z==(Kernel{frames:z.frames,..self}) && i.0==self.frames.items@.len()
        &&& z.frames.items@==self.frames.items@.push(z.frames.items@.last())
        &&& z.frames.items@.last().template==template && z.frames.items@.last().calls@.len()==0
    }
}
}
