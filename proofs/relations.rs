use vstd::prelude::*;

verus! {

pub struct Env<T> {
    pub places: Seq<T>,
    pub receiver: T,
    pub result: T,
    pub thrown: T,
    pub escaped: T,
}

pub type Edges<T> = ISet<(T, T)>;
pub type State<T, V> = ISet<(T, V)>;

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

pub(crate) open spec fn exact<T>(body: Seq<Action>, env: Env<T>, e: Edges<T>) -> bool {
    forall |s:T, t:T| #[trigger] e.contains((s,t)) <==> exists |i:int| 0 <= i < body.len() && requires_flow(#[trigger] body[i],env,s,t)
}

pub(crate) open spec fn closed<T,V>(edges: Edges<T>, state: State<T,V>) -> bool {
    forall |s: T, t: T, v: V| edges.contains((s,t)) && state.contains((s,v)) ==> state.contains((t,v))
}

pub(crate) open spec fn answer<T,V>(seed: State<T,V>, edges: Edges<T>, state: State<T,V>) -> bool {
    &&& seed.subset_of(state)
    &&& closed(edges, state)
    &&& forall |other: State<T,V>| seed.subset_of(other) && #[trigger] closed(edges, other) ==> state.subset_of(other)
}

pub(crate) proof fn determinate<T,V>(seed: State<T,V>, e: Edges<T>, a: State<T,V>, b: State<T,V>)
    requires answer(seed,e,a), answer(seed,e,b),
    ensures a == b,
{ assert(a =~= b); }

/// A new edge or seed may start from the previous answer. This equivalence
/// gives late registration and incremental publication the same contract.
pub(crate) proof fn extend<T,V>(seed: State<T,V>, e: Edges<T>, old: State<T,V>, extra: State<T,V>, f: Edges<T>, result: State<T,V>)
    requires answer(seed,e,old), e.subset_of(f), answer(old.union(extra),f,result),
    ensures answer(seed.union(extra),f,result),
{
    assert forall |other: State<T,V>| seed.union(extra).subset_of(other) && #[trigger] closed(f, other) implies result.subset_of(other) by {
        assert(closed(e, other));
        assert(seed.subset_of(other));
        assert(old.union(extra).subset_of(other));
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

pub(crate) proof fn substitute<T>(a: Action, i: Env<Place>, o: Env<T>, edge: Option<Flow<Place>>, out: Option<Flow<T>>)
    requires evaluates(i,a,edge), match edge {None => out is None, Some(e) => bound(o,e,out)},
    ensures forall |d:Env<T>| #[trigger] chain(i,o,d) ==> evaluates(d,a,out),
{
    assert forall |d:Env<T>| #[trigger] chain(i,o,d) implies evaluates(d,a,out) by {
        if let Some(e) = edge { assert(requires_flow(a,i,e.source,e.target)); }
    }
}
}

verus! {
/// Re-entry at an identity, including through a true alias, cannot invent a
/// value. This applies to any number of independent self-copies at once.
pub(crate) proof fn independent<T,V>(seed: State<T,V>, e: Edges<T>, state: State<T,V>)
    requires answer(seed,e,state), forall |s:T,t:T| #[trigger] e.contains((s,t)) ==> s == t,
    ensures state == seed,
{
    assert(closed(e,seed));
    assert(state =~= seed);
}

pub(crate) proof fn recursive<T,V>(e: Edges<T>, current: State<T,V>, input:T, output:T, next: State<T,V>)
    requires closed(e,current), e.contains((input,output)),
        answer(current,e.insert((output,output)),next),
    ensures current == next,
        forall |v:V| #[trigger] current.contains((input,v)) ==> next.contains((output,v)),
{
    assert(closed(e.insert((output,output)),current));
    assert(current =~= next);
}
}

verus! {
impl<T:Copy> Call<'_,T> {
    pub(crate) open spec fn defined(self,i:int) -> bool {
        let n=i-4;
        let v=self.caller.places@;
        if i==0 { self.result<v.len() }
        else if i==3 { self.receiver matches Some(r) ==> r<v.len() }
        else if i<4 { true }
        else { self.parameters@[n] < self.callee.places.len() && (n<self.arguments.len() ==> self.arguments@[n]<v.len()) }
    }
    pub(crate) open spec fn links(self,i:int,s:T,t:T) -> bool {
        let n=i-4;
        let c=self.caller.env();
        let d=self.callee.env();
        if i==0 { s==d.result && t==c.places[self.result as int] }
        else if i==1 { s==d.thrown && t==c.thrown }
        else if i==2 { s==d.escaped && t==c.escaped }
        else if i==3 { t==d.receiver && s==match self.receiver { Some(r)=>c.places[r as int], None=>self.undefined } }
        else { t==d.places[self.parameters@[n] as int] && s==if n<self.arguments.len() { c.places[self.arguments@[n] as int] } else { self.undefined } }
    }
}
}
