verus! {
type Code=Seq<Option<Summary>>;
spec fn calls(b:Option<Summary>)->nat {
    match b { Some(s)=>s.calls@.len(),None=>0 }
}
use crate::law::total;
pub(super) closed spec fn sites(c:Code)->nat {total(c,|b:Option<Summary>|calls(b))}
proof fn part(c:Code,j:int)
    requires 0<=j<c.len()
    ensures calls(c[j])<=sites(c)
    decreases c.len()
{
    if j+1<c.len() {part(c.drop_last(),j);}
}
proof fn work(v:Seq<Frame>,c:Code)
    requires forall |i:int| 0<=i<v.len() ==> {
        let f=#[trigger] v[i];
        let k=f.template.index() as int;
        k<c.len() && f.calls@.len()<=calls(c[k])
    }
    ensures total(v,|f:Frame|f.calls@.len())<=v.len()*sites(c)
    decreases v.len()
{
    if v.len()!=0 {
        work(v.drop_last(),c);
        part(c,v.last().template.index() as int);
        assert(v.len()*sites(c)==v.drop_last().len()*sites(c)+sites(c)) by(nonlinear_arith)
            requires v.len()==v.drop_last().len()+1;
    }
}

impl Frames {
    pub(super) closed spec fn bounded(self,z:Self,c:Code)->bool {
        let r=self.items@.len();
        let n=sites(c);
        let budget=r+(r+n)*n;
        &&& z.items@.len()<=budget
        &&& z.attempts()<=budget*n
    }
    pub(super) closed spec fn attempts(self)->nat {total(self.items@,|f:Frame|f.calls@.len())}
    pub(super) closed spec fn roots(self)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> (#[trigger] self.items@[i]).calls@.len()==0 && self.items@[i].parent is None
    }
    spec fn routed(self,c:Code,frame:Frame,n:nat)->bool {
        let t=frame.template.index() as int;
        &&& t<c.len() && frame.calls@.len()==n
        &&& c[t] matches Some(b) && n<=b.calls@.len() && (forall |j:int| 0<=j<n ==> {
            let k=(#[trigger] frame.calls@[j]).index() as int;
            k<self.items@.len() && self.items@[k].template==b.calls@[j].callee
        })
    }
    pub(super) closed spec fn expanded(self,c:Code,i:int)->bool {
        forall |k:int| 0<=k<self.items@.len() ==> {
            let frame=#[trigger] self.items@[k];
            if k<i { self.routed(c,frame,calls(c[frame.template.index() as int])) } else { frame.calls@.len()==0 }
        }
    }

    pub(super) closed spec fn room(self)->bool { self.items@.len()<=u32::MAX }
    pub(super) closed spec fn ordered(self)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> ((#[trigger] self.items@[i]).parent matches Some(p) ==> p.index()<i)
    }
    pub(super) closed spec fn allocated(self,z:Self,t:TemplateId,p:Option<InstanceId>,id:InstanceId)->bool {
        &&& id.index()==self.items@.len()
        &&& z.items@==self.items@.push(z.items@.last()) && z.items@.last().template==t && z.items@.last().parent==p && z.items@.last().calls@.len()==0
    }
    spec fn requested(self,z:Self,owner:InstanceId,t:TemplateId,id:InstanceId)->bool {
        &&& z.ordered() && id.index()<z.items@.len() && z.items@[id.index() as int].template==t
        &&& z.items@==self.items@ || self.allocated(z,t,Some(owner),id)
    }
}
}