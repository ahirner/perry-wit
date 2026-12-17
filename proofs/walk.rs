verus! {
pub(super) struct Universe {
    pool:Seq<OriginWord>,
    index:Map<OriginSetId,OriginNode>,
    ordered:Map<OriginSetId,Seq<OriginWord>>,
    members:Map<OriginSetId,Set<OriginId>>,
}
pub(super) trait Contents:Sized {spec fn universe(&self)->Universe;}

pub(super) open spec fn distinct(v:Seq<OriginWord>)->bool {
    &&& v.len()<=usize::MAX
    &&& forall|i:int|0<=i<v.len() ==> #[trigger] v[i].valid() && 0<v[i].remaining()<=32
    &&& forall|i:int,j:int|0<=i<j<v.len() ==> #[trigger] v[i].block()<#[trigger] v[j].block()
    &&& forall|i:int,j:int,x:OriginId|0<=i<j<v.len() && #[trigger] v[i].has(x) ==> !#[trigger] v[j].has(x)
    &&& forall|i:int,j:int,x:OriginId,y:OriginId|0<=i<j<v.len() && #[trigger] v[i].has(x) && #[trigger] v[j].has(y) ==> x.0<y.0
}

pub(super) open spec fn canonical(u:Universe,m:Members)->bool {
    match m {
        Members::Set(k)=>u.valid() && u.contains_key(k) && distinct(u.words(k)),
        _=>true,
    }
}

pub(super) open spec fn suffix(v:Seq<OriginWord>,n:nat,id:OriginId)->bool {
    exists |i:int| n<=i<v.len() && #[trigger] v[i].has(id)
}

pub(super) open spec fn member(u:Universe,m:Members,id:OriginId)->bool {
    match m {
        Members::Empty=>false,
        Members::One(x)=>id==x,
        Members::Set(k)=>suffix(u.words(k),0,id),
    }
}

pub(super) open spec fn width(u:Universe,m:Members)->nat {
    match m {Members::Empty=>0,Members::One(_)=>1,Members::Set(k)=>u.words(k).len()}
}

impl Walk {
    spec fn words(self,u:Universe)->Seq<OriginWord>{if let Some(id)=self.rest{u.words(id)}else{seq![]}}

    pub(super) closed spec fn probes(self)->nat{self.probes@}
    pub(super) closed spec fn scans(self,u:Universe)->nat{(self.words(u).len()-self.position()) as nat}

    spec fn position(self)->nat {(self.horizon+self.span.at-self.span.end) as nat}

    spec fn backing(self,u:Universe)->bool{
        let v=self.words(u);
        &&& self.rest.is_some() ==> u.valid() && u.contains_key(self.rest.unwrap())
        &&& self.span.at<=self.span.end<=u.pool.len()
        &&& self.span.end-self.span.at<=self.horizon<=v.len()<=usize::MAX
        &&& forall|j:int|0<=j<self.span.end-self.span.at ==> #[trigger] u.pool[self.span.at+j]==v[self.position()+j]
    }

    pub(super) closed spec fn has(self,u:Universe,id:OriginId)->bool {
        self.active.has(id) || suffix(self.words(u),self.position(),id)
    }

    pub(super) closed spec fn ready(self,u:Universe)->bool{
        let v=self.words(u);
        &&& self.backing(u)
        &&& self.active.valid() && self.active.remaining()<=32
        &&& self.position()<=v.len() && distinct(v)
        &&& self.active.remaining()>0 ==> forall|i:int|self.position()<=i<v.len() ==> self.active.block()<#[trigger] v[i].block()
        &&& forall|x:OriginId,y:OriginId|#[trigger] self.active.has(x) && #[trigger] suffix(v,self.position(),y) ==> x.0<y.0
    }

    pub(super) closed spec fn fuel(self,u:Universe)->nat {
        (32*(self.words(u).len()-self.position())+self.active.remaining()) as nat
    }

    pub(super) open spec fn starts(self,u:Universe,m:Members)->bool {
        &&& self.ready(u) && self.fuel(u)<=32*width(u,m)
        &&& self.probes()==0 && self.scans(u)<=width(u,m)
        &&& forall|id:OriginId|#[trigger] self.has(u,id)==member(u,m,id)
    }

    pub(super) open spec fn took(self,b:Walk,u:Universe,out:Option<OriginId>)->bool {
        &&& b.ready(u) && self.probes()<=b.probes()<=self.probes()+1
        &&& if let Some(id)=out {
            &&& self.has(u,id)
            &&& b.fuel(u)<self.fuel(u)
            &&& forall|x:OriginId| #[trigger] b.has(u,x)==(self.has(u,x) && id!=x)
            &&& forall|x:OriginId| #[trigger] b.has(u,x) ==> id.0<x.0
        }else{forall|x:OriginId| !self.has(u,x)}
    }

    spec fn prepared(self,b:Walk,u:Universe,ok:bool)->bool {
        &&& b.ready(u) && ok==(b.active.remaining()>0)
        &&& if self.active.remaining()==0 { self.shifted(b,u,ok) } else {b==self}
        &&& forall|x:OriginId| #![trigger b.has(u,x)] #![trigger self.has(u,x)] b.has(u,x)==self.has(u,x)
        &&& !ok ==> forall|x:OriginId| !self.has(u,x)
    }
}
}
