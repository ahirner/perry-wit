verus! {
impl Walk {
    pub(super) closed spec fn paid(self,prior:Walk,u:Universe)->nat {
        self.probes()+prior.probes()+2*self.scans(u)+prior.scans(u)+if self.active.remaining()>0{1nat}else{0nat}
    }

    pub(super) open spec fn added(self,prior:Walk,u:Universe,id:OriginId)->bool {
        self.has(u,id) && !prior.has(u,id)
    }

    spec fn pending(self,p:Walk,b:Walk,q:Walk,u:Universe,extra:nat)->bool{
        &&& b.ready(u) && q.ready(u) && b.paid(q,u)<=self.paid(p,u)+extra
        &&& self.probes()<=b.probes() && p.probes()<=q.probes()
        &&& forall|x:OriginId| #[trigger] b.added(q,u,x)==self.added(p,u,x)
    }

    pub(super) open spec fn advanced(self,p:Walk,b:Walk,q:Walk,u:Universe,out:Option<OriginId>)->bool {
        &&& b.ready(u) && q.ready(u)
        &&& b.paid(q,u)<=self.paid(p,u)+1
        &&& self.probes()<=b.probes() && p.probes()<=q.probes()
        &&& if let Some(id)=out {
            &&& self.added(p,u,id)
            &&& forall|x:OriginId| #[trigger] b.added(q,u,x)==(self.added(p,u,x) && id!=x)
            &&& forall|x:OriginId| #[trigger] b.added(q,u,x) ==> id.0<x.0
        }else{forall|x:OriginId| !self.added(p,u,x)}
    }

    proof fn finished(self,u:Universe)
        requires self.ready(u),self.active.remaining()==0,self.position()==self.words(u).len(),
        ensures forall|x:OriginId| !self.has(u,x),
    {
        assert forall|x:OriginId| !self.has(u,x) by {
            if self.active.has(x){crate::words::position(self.active,x);}
        }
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

    proof fn refreshed(self,b:Walk,u:Universe)
        requires self.ready(u),self.active.remaining()==0,self.shifted(b,u,true),
        ensures forall|x:OriginId| #[trigger] b.has(u,x)==self.has(u,x),b.active.remaining()>0,
    {
        self.carry(b,u);
        assert forall|x:OriginId| #[trigger] b.has(u,x)==self.has(u,x) by {
            if self.active.has(x){crate::words::position(self.active,x);}
        }
    }

    proof fn after_block(self,u:Universe,x:OriginId)
        requires self.ready(u),suffix(self.words(u),self.position(),x),self.active.remaining()>0,
        ensures self.active.block()<x.0/32,
    {
        let v=self.words(u);
        let j=choose|i:int|self.position()<=i<v.len() && v[i].has(x);
        crate::words::position(v[j],x);
    }

    proof fn skipped(self,p:Walk,q:Walk,u:Universe)
        requires self.ready(u),p.ready(u),p.shifted(q,u,true),
            self.active.remaining()>0,p.active.remaining()==0 || p.active.block()<self.active.block(),
        ensures forall|x:OriginId| #[trigger] self.added(q,u,x)==self.added(p,u,x),
    {
        p.carry(q,u);
        assert forall|x:OriginId| #[trigger] self.added(q,u,x)==self.added(p,u,x) by {
            if self.has(u,x) && p.active.has(x) {
                crate::words::position(p.active,x);
                if self.active.has(x){crate::words::position(self.active,x);}
                else{self.after_block(u,x);}
            }
        }
    }

    spec fn same_cursor(self,b:Walk)->bool{
        &&& self.rest==b.rest && self.span==b.span && self.horizon==b.horizon && self.probes()==b.probes()
    }

    proof fn masked(self,p:Walk,b:Walk,u:Universe)
        requires self.ready(u),p.ready(u),self.same_cursor(b),
            self.active.remaining()>0,
            p.scans(u)==0 || (p.active.remaining()>0 && p.active.block()>=self.active.block()),
            self.active.block()==b.active.block(), b.active.valid(),b.active.remaining()<=32,
            forall|x:OriginId| #[trigger] b.active.has(x)==(self.active.has(x) && !p.active.has(x)),
        ensures b.ready(u),forall|x:OriginId| #[trigger] b.added(p,u,x)==self.added(p,u,x),
            forall|x:OriginId| #[trigger] b.active.has(x) ==> !p.has(u,x),
    {
        assert forall|x:OriginId| #[trigger] b.active.has(x) implies !p.has(u,x) by {
            crate::words::position(b.active,x);
            if suffix(p.words(u),p.position(),x){p.after_block(u,x);}
        }
    }

    proof fn yielded(self,b:Walk,u:Universe,out:Option<OriginId>)
        requires self.ready(u),self.same_cursor(b),self.active.removed(b.active,out),out.is_some(),
        ensures self.took(b,u,out),
    {}
}
}

verus! {
impl Walk {
    pub(super) proof fn budget(self,q:Walk,u:Universe)
        ensures self.probes()+q.probes()<=self.paid(q,u)<=self.probes()+q.probes()+2*self.scans(u)+q.scans(u)+1,
    {}
}
}
