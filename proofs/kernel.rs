verus! {
use crate::sharing;
type Code=Seq<Summary>;
impl Kernel {
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        &&& self.frames.roots() && self.frames.items@.len()<=u32::MAX && self.rows.start(t)
        &&& self.frames.known(c) && sharing::defined(c) && c.len()<=u32::MAX+1
        &&& forall |i:int| 0<=i<c.len() ==> (#[trigger] c[i]).defined()
    }
    #[verifier::opaque]
    spec fn run(self,z:Self,code:&[Summary],t:&TypeTable,q:Agenda,w:Transfer,free:Seq<bool>,lay:crate::transfer::Lay,out:Option<Closure>)->bool {
        let d=Dispatch{frames:&z.frames,types:t,code};
        &&& d.ready() && z.agenda.size()==0
        &&& d.submitted(self.agenda,q) && self.rows.saturated(w,q,t)
        &&& out matches Some(Closure::Specialized(xs)) && w.handoff(z.rows,&d,free,lay,xs@) && xs@.len()==z.frames.items@.len()
    }
    pub(super) closed spec fn completed(self,z:Self,c:&[Summary],t:&TypeTable,free:Seq<bool>,lay:crate::transfer::Lay,out:Option<Closure>)->bool {
        &&& z.frames.placed(self.frames,c@,out==Some(Closure::Guarded))
        &&& if out==Some(Closure::Guarded) {
            self.agenda==z.agenda && self.rows==z.rows
        } else {
            exists |q:Agenda,w:Transfer| #[trigger] self.run(z,c,t,q,w,free,lay,out)
        }
    }
}
}
