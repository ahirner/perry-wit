verus! {
impl Walk {
    pub(super) closed spec fn tail(self,u:Universe)->nat {self.scans(u)+self.rest.is_some() as nat}

    pub(super) open spec fn added(self,prior:Walk,u:Universe,id:OriginId)->bool {
        self.has(u,id) && !prior.has(u,id)
    }

    spec fn prior_reads(self,next:Walk,u:Universe)->bool {
        next.probes()+next.tail(u)==self.probes()+self.tail(u)
    }

    spec fn pending(self,p:Walk,b:Walk,q:Walk,u:Universe)->bool{
        &&& b.ready(u) && q.ready(u)
        &&& self.probes()<=b.probes() && p.probes()<=q.probes()
        &&& b.probes()+b.scans(u)==self.probes()+self.scans(u)
        &&& forall|x:OriginId| #![trigger b.added(q,u,x)] #![trigger self.added(p,u,x)] b.added(q,u,x)==self.added(p,u,x)
    }

    pub(super) open spec fn advanced(self,p:Walk,b:Walk,q:Walk,u:Universe,out:Option<OriginId>)->bool {
        &&& b.ready(u) && q.ready(u)
        &&& b.probes()+b.scans(u)==self.probes()+self.scans(u)+out.is_none() as nat
        &&& crate::coverage::costed() ==> q.probes()+q.tail(u)==p.probes()+p.tail(u)
        &&& self.probes()<=b.probes() && p.probes()<=q.probes()
        &&& if let Some(id)=out {
            &&& self.added(p,u,id)
            &&& forall|x:OriginId| #[trigger] b.added(q,u,x)==(self.added(p,u,x) && id!=x)
            &&& forall|x:OriginId| #[trigger] b.added(q,u,x) ==> id.0<x.0
        }else{forall|x:OriginId| !self.added(p,u,x)}
    }

    proof fn carry(self,b:Walk,u:Universe)
        requires self.ready(u),self.shifted(b,u,true),
        ensures forall|x:OriginId| self.has(u,x) == (self.active.has(x)|| #[trigger] b.has(u,x)),
            b.active.remaining()>0,
    {
        let v=self.words(u);
        assert forall|x:OriginId| self.has(u,x) == (self.active.has(x)|| #[trigger] b.has(u,x)) by {
            if suffix(v,self.position(),x){
                let j=choose|i:int|self.position()<=i<v.len() && v[i].has(x);
                if j>self.position(){assert(suffix(v,b.position(),x));}
            }
        }
    }
}
}
