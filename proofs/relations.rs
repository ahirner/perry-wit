use vstd::prelude::*;

verus! {
pub(super) open spec fn step(p:Seq<OriginId>,x:OriginId,n:nat)->Option<OriginId>
    decreases n
{
    if !x.forwarded() {Some(x)}
    else if n==0 || x.0.1>=p.len() {None}
    else {step(p,p[x.0.1 as int],(n-1) as nat)}
}
pub(super) open spec fn owner(p:Seq<OriginId>,x:OriginId)->Option<OriginId> {step(p,x,p.len())}

type Env<T> = spec_fn(Place) -> T;

impl InstanceId {
    pub(crate) open spec fn at(self,r:Register)->Slot { Slot((self.0,r)) }

    pub(crate) open spec fn env(self)->Env<Slot> {
        |p:Place| match p {
            Place::Local(i)=>self.at(i),
            Place::Result=>self.at((u32::MAX-2) as u32),
            Place::Exception(Some(r))=>self.at(r),
            Place::Exception(None)=>self.at((u32::MAX-3) as u32),
            Place::Outside=>self.at((u32::MAX-4) as u32),
        }
    }
}

pub(crate) open spec fn edge<T>(a:Env<T>,b:Env<T>,p:Place,q:Place)->Flow<T> {
    Flow{source:a(p),target:b(q)}
}

/// A wrapper may rename either endpoint, including exits and aliased actuals.
pub(crate) open spec fn composes<T>(a:Env<T>,b:Env<T>,p:Place,q:Place,out:Flow<T>)->bool {
    forall |u:Env<Place>,v:Env<Place>,x:Place,y:Place|
        #[trigger] edge(u,v,x,y)==(Flow{source:p,target:q}) ==> edge(|i|a(u(i)),|i|b(v(i)),x,y)==out
}
}
