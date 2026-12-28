use vstd::prelude::*;

verus! {
type Env<T> = spec_fn(Place) -> Option<T>;

impl Binding {
    pub(crate) open spec fn valid(self)->bool { self.size <= LOCAL_LIMIT }
    pub(crate) open spec fn locals(self)->Seq<Slot> {
        Seq::new(self.size as nat,|i:int| Slot((self.owner.0,i as u32)))
    }

    pub(crate) open spec fn env(self)->Env<Slot> {
        let f=self.owner.0;
        |p:Place| match p {
            Place::Local(i)=> if i<self.size {Some(self.locals()[i as int])} else {None},
            Place::Receiver=>Some(Slot((f,(u32::MAX-1) as u32))),
            Place::Result=>Some(Slot((f,(u32::MAX-2) as u32))),
            Place::Exception=>Some(Slot((f,(u32::MAX-3) as u32))),
            Place::Outside=>Some(Slot((f,(u32::MAX-4) as u32))),
            Place::Undefined=>Some(UNDEFINED),
        }
    }
}

pub(crate) open spec fn edge<T>(a:Env<T>,b:Env<T>,p:Place,q:Place)->Option<Flow<T>> {
    match (a(p),b(q)) {
        (Some(source),Some(target))=>Some(Flow{source,target}),
        _=>None,
    }
}

pub(crate) open spec fn through<T>(i:Env<Place>,o:Env<T>)->Env<T> {
    |p:Place| match i(p) {Some(x)=>o(x),None=>None}
}

/// A wrapper may rename either endpoint, including exits and aliased actuals.
pub(crate) open spec fn composes<T>(a:Env<T>,b:Env<T>,p:Place,q:Place,out:Option<Flow<T>>)->bool {
    forall |u:Env<Place>,v:Env<Place>,x:Place,y:Place|
        #[trigger] edge(u,v,x,y)==Some(Flow{source:p,target:q}) ==> edge(through(u,a),through(v,b),x,y)==out
}
}
