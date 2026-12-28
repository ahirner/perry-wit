use vstd::prelude::*;

verus! {

pub struct Env<T> {
    pub places: Seq<T>,
    pub receiver: T,
    pub result: T,
    pub thrown: T,
    pub escaped: T,
}

pub(crate) open spec fn requires_flow<T>(a: Action, env: Env<T>, src: T, dst: T) -> bool {
    let v = env.places;
    match a {
        Action::Assign(x, y) => src == v[y as int] && dst == v[x as int],
        Action::Read(x, field) => src == v[field as int] && dst == v[x as int],
        Action::Write(field, x) => src == v[x as int] && dst == v[field as int],
        Action::Return(x) => src == v[x as int] && dst == env.result,
        Action::Throw(x) => src == v[x as int] && dst == env.thrown,
        Action::Escape(x) => src == v[x as int] && dst == env.escaped,
    }
}

impl<T> Env<T> {
    pub(crate) open spec fn lookup(self, p: Place) -> Option<T> {
        match p {
            Place::Local(i) => if i < self.places.len() { Some(self.places[i as int]) } else { None },
            Place::Receiver => Some(self.receiver),
            Place::Result => Some(self.result),
            Place::Exception => Some(self.thrown),
            Place::Outside => Some(self.escaped),
        }
    }
}

impl Binding {
    pub(crate) open spec fn valid(self)->bool { self.size <= LOCAL_LIMIT }
    pub(crate) open spec fn env(self)->Env<Slot> {
        let f=self.owner.0;
        Env {
            places: Seq::new(self.size as nat,|i:int| Slot((f,i as u32))),
            receiver: Slot((f,(u32::MAX-1) as u32)), result: Slot((f,(u32::MAX-2) as u32)),
            thrown: Slot((f,(u32::MAX-3) as u32)), escaped: Slot((f,(u32::MAX-4) as u32)),
        }
    }
}

pub(crate) open spec fn bound<T>(b: Env<T>, e: Flow<Place>, out: Option<Flow<T>>) -> bool {
    match (b.lookup(e.source), b.lookup(e.target)) {
        (Some(s), Some(t)) => out == Some(Flow {source:s,target:t}),
        _ => out is None,
    }
}

pub(crate) open spec fn defined(a: Action, n: nat) -> bool {
    match a {
        Action::Assign(i,j) | Action::Read(i,j) | Action::Write(i,j) => i < n && j < n,
        Action::Return(i) | Action::Throw(i) | Action::Escape(i) => i < n,
    }
}

pub(crate) open spec fn evaluates<T>(b: Env<T>, a: Action, out: Option<Flow<T>>) -> bool {
    &&& out is Some <==> defined(a,b.places.len())
    &&& out matches Some(e) ==> requires_flow(a,b,e.source,e.target)
    &&& out is Some ==> forall |s:T,t:T| #[trigger] requires_flow(a,b,s,t) <==> out == Some(Flow {source:s,target:t})
}

pub(crate) open spec fn summarizes(a: Action, e: Flow<Place>) -> bool {
    let identity = Env {
        places: Seq::new(usize::MAX as nat + 1, |i:int| Place::Local(i as usize)),
        receiver: Place::Receiver, result: Place::Result, thrown: Place::Exception, escaped: Place::Outside,
    };
    requires_flow(a, identity, e.source, e.target)
}
}

verus! {
/// Pointwise composition applies to the whole frame, including exits.
pub(crate) open spec fn chain<T>(inner: Env<Place>, outer: Env<T>, direct: Env<T>) -> bool {
    &&& direct.places.len() == inner.places.len()
    &&& forall |i:int| 0 <= i < inner.places.len() ==> outer.lookup(#[trigger] inner.places[i]) == Some(direct.places[i])
    &&& outer.lookup(inner.receiver) == Some(direct.receiver)
    &&& outer.lookup(inner.result) == Some(direct.result)
    &&& outer.lookup(inner.thrown) == Some(direct.thrown)
    &&& outer.lookup(inner.escaped) == Some(direct.escaped)
}

pub(crate) open spec fn composes<T>(o:Env<T>,e:Flow<Place>,out:Option<Flow<T>>)->bool {
    forall |i:Env<Place>,a:Action,d:Env<T>| #[trigger] evaluates(i,a,Some(e)) && #[trigger] chain(i,o,d) ==> evaluates(d,a,out)
}
}
