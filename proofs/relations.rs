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

impl<T: Copy> Binding<'_, T> {
    pub(crate) open spec fn env(self) -> Env<T> {
        Env { places: self.places@, receiver: self.receiver, result: self.result, thrown: self.thrown, escaped: self.escaped }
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

verus! {
impl<T:Copy> Call<'_,T> {
    pub(crate) open spec fn count(self) -> nat {
        let p=self.parameters@.len();
        let a=self.arguments@.len();
        4 + p + (if self.rest is Some { if a>p {(a-p) as nat}else{0nat} } else { 0 })
            + (if self.spread is Some { (if p>a {(p-a) as nat}else{0nat}) + (if self.rest is Some {1nat} else {0nat}) } else { 0 })
    }
    pub(crate) open spec fn arg(self,n:int) -> Option<Register> {
        if n<self.arguments.len() { Some(self.arguments@[n]) }
        else if n<self.parameters.len() { None } else { self.spread }
    }
    pub(crate) open spec fn formal(self,n:int) -> Register {
        let p=self.parameters.len();
        let j=n+self.arguments.len()-p;
        if n<p { self.parameters@[n] } else if j<p && n>=self.arguments.len() { self.parameters@[j] }
        else { self.rest->Some_0 }
    }
    pub(crate) open spec fn defined(self,i:int) -> bool {
        let v=self.caller.places@;
        if i==0 { self.result<v.len() }
        else if i==3 { self.receiver matches Some(r) ==> r<v.len() }
        else if i<4 { true }
        else { self.formal(i-4)<self.callee.places.len() && (self.arg(i-4) matches Some(a) ==> a<v.len()) }
    }
    pub(crate) open spec fn links(self,i:int,s:T,t:T) -> bool {
        let c=self.caller.env();
        let d=self.callee.env();
        if i==0 { s==d.result && t==c.places[self.result as int] }
        else if i==1 { s==d.thrown && t==c.thrown }
        else if i==2 { s==d.escaped && t==c.escaped }
        else {
            let input=if i==3 {self.receiver} else {self.arg(i-4)};
            t==(if i==3 {d.receiver} else {d.places[self.formal(i-4) as int]})
            && s==match input { Some(r)=>c.places[r as int], None=>self.undefined }
        }
    }
}
}
