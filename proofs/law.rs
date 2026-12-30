use vstd::prelude::*;
verus! {
pub broadcast proof fn inserts<T>(s: Seq<T>, i: int, x: T)
    requires 0 <= i <= s.len(),
    ensures (#[trigger] s.insert(i, x)).to_set() =~= s.to_set().insert(x),
{
    broadcast use Seq::<_>::to_set_ensures;
    let t = s.insert(i, x);
    assert(t[i] == x);
    assert forall |r: T| s.contains(r) implies t.contains(r) by {
        let j = s.index_of(r);
        assert(t[if j < i { j } else { j + 1 }] == r);
    }
}

pub broadcast proof fn word_quotient(n: int, d: int)
    requires d == 8 || d == 16,
    ensures #[trigger] (n / d) == if d == 16 { n / 16 } else { n / 8 },
{}

pub open spec fn projected<T>(stored: Set<T>, p: spec_fn(T) -> T) -> bool { forall |x: T| #[trigger] stored.contains(x) ==> p(x) == x }
pub open spec fn disjoint_classes<T>(s: Set<T>, t: Set<T>, p: spec_fn(T) -> T) -> bool {
    forall |a: T, b: T| #[trigger] s.contains(a) && #[trigger] t.contains(b) && p(a) == p(b) ==> a == b
}
pub broadcast proof fn stored_once<T>(s: Set<T>, t: Set<T>, p: spec_fn(T) -> T)
    requires projected(s, p), projected(t, p),
    ensures #[trigger] disjoint_classes(s, t, p),
{}

pub open spec fn total<T>(s: Seq<T>, f: spec_fn(T) -> nat) -> nat decreases s.len() {
    if s.len() == 0 { 0 } else { total(s.drop_last(), f) + f(s.last()) }
}
pub broadcast proof fn charge<T>(s:Seq<T>, x:T, f:spec_fn(T)->nat)
    ensures #[trigger] total(s.push(x),f) == total(s,f) + f(x),
{
    assert(s.push(x).drop_last() =~= s);
}
pub broadcast proof fn total_update<T>(s: Seq<T>, i: int, x: T, f: spec_fn(T) -> nat)
    requires 0 <= i < s.len(),
    ensures #[trigger] total(s.update(i, x), f) + f(s[i]) == total(s, f) + f(x),
    decreases s.len(),
{
    let z = s.update(i, x);
    if i == s.len() - 1 { assert(z.drop_last() =~= s.drop_last()); }
    else { assert(z.drop_last() =~= s.drop_last().update(i, x)); total_update(s.drop_last(), i, x, f); }
}

/// Every upper bound contains the seeds and all images, and these suffice.
pub open spec fn generated<B>(seed:ISet<B>,out:ISet<B>,closed:spec_fn(ISet<B>)->bool)->bool {
    forall |z:ISet<B>| #![trigger out.subset_of(z)] #![trigger seed.subset_of(z)] out.subset_of(z) <==> (seed<=z && closed(z))
}

pub trait Order: Sized + Structural {
    spec fn le(self, rhs: Self) -> bool;
    proof fn ordered(self, b: Self, c: Self)
        ensures self.le(self), self.le(b) && b.le(self) ==> self == b, self.le(b) && b.le(c) ==> self.le(c);
}
pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    a.le(j) && b.le(j) && forall |u: T| a.le(u) && b.le(u) ==> #[trigger] j.le(u)
}
pub open spec fn sup<A,T:Order>(s:Seq<A>, f:spec_fn(A)->T, x:T) -> bool {
    forall |u:T| #[trigger] x.le(u) <==> (forall |a:A| #[trigger] s.contains(a) ==> f(a).le(u))
}
pub proof fn fold<A,T:Order>(s:Seq<A>,f:spec_fn(A)->T,a:A,x:T,y:T)
    requires sup(s,f,x), least(x,f(a),y),
    ensures sup(s.push(a),f,y)
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    let t=s.push(a);
    assert forall |u:T| #[trigger] y.le(u) <==> (forall |b:A| #[trigger] t.contains(b) ==> f(b).le(u)) by {
        x.ordered(y,u);
        f(a).ordered(y,u);
        assert(t.contains(a));
        assert forall |b:A| #[trigger] s.contains(b) implies t.contains(b) by {}
    }
}
pub broadcast proof fn dominated<T: Order>(a: T, b: T, j: T)
    requires #[trigger] least(a, b, j),
    ensures a.le(b) <==> j == b, b.le(a) <==> j == a,
{
    a.ordered(b, j); b.ordered(a, j); j.ordered(a, b); j.ordered(b, a);
}
pub broadcast proof fn reflexive<T: Order>(x: T) ensures #[trigger] x.le(x) { x.ordered(x, x); }

pub type Rule<T> = spec_fn(T, Option<T>) -> bool;
pub type Keep<T> = spec_fn(T) -> bool;

/// None denotes a local conflict. Some(y) requires y.
pub open spec fn stable<T>(r: Rule<T>, keep: Keep<T>) -> bool {
    forall |x: T, y: Option<T>| #[trigger] r(x, y) && keep(x) ==> (y matches Some(z) && keep(z))
}
pub open spec fn survives<T>(r: Rule<T>, x: T) -> bool {
    exists |keep: Keep<T>| #[trigger] stable(r, keep) && keep(x)
}
pub open spec fn trail<T>(r: Rule<T>, p: Seq<T>) -> bool {
    p.len() > 0 && r(p[0], None) &&
    forall |i: int| 0 < i < p.len() ==> r(#[trigger] p[i], Some(p[i-1]))
}
#[verifier::opaque]
pub open spec fn reachable<T>(r: Rule<T>, x: T) -> bool {
    exists |p: Seq<T>| #[trigger] trail(r, p) && p.last() == x
}

pub proof fn follow<T>(r: Rule<T>, y: Option<T>, x: T)
    requires r(x, y), y matches Some(a) ==> reachable(r, a)
    ensures reachable(r, x)
{
    reveal(reachable);
    if let Some(a) = y {
        let p = choose |p: Seq<T>| trail(r, p) && p.last() == a;
        assert(trail(r, p.push(x)));
    } else {
        assert(trail(r, seq![x]));
    }
}

pub proof fn obstruction<T>(r: Rule<T>, x: T)
    ensures reachable(r, x) == !survives(r, x)
{
    reveal(reachable);
    let keep = |a: T| !reachable(r, a);
    assert forall |a: T, y: Option<T>| #[trigger] r(a, y) && keep(a)
        implies (y matches Some(z) && keep(z)) by {
        if y is None || reachable(r, y.unwrap()) { follow(r, y, a); }
    }
    assert(stable(r, keep));
    if survives(r, x) && reachable(r, x) {
        let m = choose |m: Keep<T>| stable(r, m) && m(x);
        let p = choose |p: Seq<T>| trail(r, p) && p.last() == x;
        let v = p.map_values(m);
        v.index_of_first_ensures(true);
        assert(v[p.len()-1]);
        let i = v.index_of_first(true).unwrap();
        assert(r(p[0], None));
        if i > 0 { assert(!v[i-1]); assert(r(p[i], Some(p[i-1]))); }
    }
}

pub type Match<T> = spec_fn(T,T)->bool;
pub open spec fn row<T>(p:Seq<T>, x:T, m:Match<T>)->Seq<T> {
    p.filter(|a:T| m(x,a))
}

/// At equal indices the interaction is unary and makes no partner read.
pub open spec fn owner<T>(p:Seq<T>,start:int,k:int,m:Match<T>,x:T,y:T)->bool {
    start<=k && k<p.len() && p[k]==x &&
        (row(p.take(k),x,m).contains(y) || (x==y && m(x,y)))
}
pub proof fn arrival<T>(p:Seq<T>,start:int,k:int,m:Match<T>,i:int,j:int)
    requires p.no_duplicates(), 0<=start<=p.len(), 0<=i<=j<p.len()
    ensures owner(p,start,k,m,p[j],p[i]) == (k==j && m(p[j],p[i]) && j>=start),
        (j>=start)==!(p.take(start).contains(p[i]) && p.take(start).contains(p[j]))
{
    if p.take(start).contains(p[j]) {
        let n=p.take(start).index_of(p[j]);
        assert(n==j);
    }
    if j<start { assert(p.take(start)[j]==p[j]); assert(p.take(start)[i]==p[i]); }
    let matches=|a:T|m(p[j],a);
    if i<j && m(p[j],p[i]) { p.take(j).lemma_filter_contains(matches,i); }
    let v=p.take(j).filter(matches);
    if v.contains(p[i]) { v.lemma_index_contains(v.index_of(p[i])); p.take(j).lemma_filter_pred(matches,v.index_of(p[i])); }
}

pub open spec fn arrivals<T>(p:Seq<T>)->Seq<(Seq<T>,T)> {
    p.map(|i:int,a:T| (p.take(i),a))
}
pub open spec fn later<T>(w:Seq<(T,bool)>,p:int,k:T)->bool {
    exists |j:int| 0<=j && p<j<w.len() && (#[trigger] w[j]).0==k
}
pub broadcast proof fn later_push<T>(w:Seq<(T,bool)>,p:int,k:T,x:(T,bool))
    ensures #[trigger] later(w.push(x),p,k) == (later(w,p,k) || p<w.len() && x.0==k)
{
    let y=w.push(x);
    assert(y[w.len() as int]==x);
    if later(w,p,k) {
        let j=choose |j:int| 0<=j && p<j<w.len() && w[j].0==k;
        assert(y[j].0==k);
    }
    if later(y,p,k) && !(p<w.len() && x.0==k) {
        let j=choose |j:int| 0<=j && p<j<y.len() && y[j].0==k;
        assert(w[j].0==k);
    }
}
pub broadcast proof fn after<T>(p:Seq<T>,a:T)
    ensures #[trigger] arrivals(p.push(a)) =~= arrivals(p).push((p,a))
{
    assert forall |i:int| 0<=i<=p.len() implies #[trigger] p.push(a).take(i) =~= p.take(i) by {}
    assert(p.take(p.len() as int) =~= p);
}

pub broadcast proof fn extend<T>(s:Seq<T>, x:T, p:spec_fn(T)->bool)
    ensures s.push(x).all(p)==(s.all(p) && p(x)),
            #[trigger] s.push(x).any(p)==(s.any(p) || p(x))
{
    if s.all(p) && p(x) { s.lemma_all_push(p,x); }
    let t=s.push(x);
    assert(t[s.len() as int]==x);
    if t.all(p) {
        assert forall |i:int| 0<=i<s.len() implies p(#[trigger] s[i]) by { assert(t[i]==s[i]); }
    }
    if s.any(p) {
        let i=choose |i:int| 0<=i<s.len() && p(s[i]);
        assert(p(t[i]));
    }
    if t.any(p) {
        let i=choose |i:int| 0<=i<t.len() && p(t[i]);
        if i<s.len() {assert(p(s[i]));}
    }
}

pub open spec fn agrees<O,V>(x:spec_fn(O)->V,y:spec_fn(O)->V,allowed:ISet<O>)->bool {
    forall |o:O| allowed.contains(o) ==> #[trigger] x(o)==#[trigger] y(o)
}

/// An operation can forget any observations that its continuations cannot ask for.
pub proof fn restrict<O,P,V>(x:spec_fn(O)->V,y:spec_fn(O)->V,a:ISet<O>,b:ISet<P>,ask:spec_fn(P)->O)
    requires agrees(x,y,a), forall |p:P| b.contains(p) ==> a.contains(#[trigger] ask(p))
    ensures agrees(|p:P|x(ask(p)),|p:P|y(ask(p)),b)
{}
/// A history consists of observations the client can request after each step.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(A)]
pub struct System<S,A,V> {
    pub see: spec_fn(S)->V,
    pub step: spec_fn(S,A)->S,
}
pub type History<A,V> = spec_fn(Seq<A>)->V;

impl<S,A,V> System<S,A,V> {
    pub open spec fn read(self,x:S,h:Seq<A>)->V decreases h.len() {
        if h.len()==0 {(self.see)(x)}
        else {self.read((self.step)(x,h[0]),h.drop_first())}
    }

    pub open spec fn view(self,x:S)->History<A,V> {
        |h:Seq<A>| self.read(x,h)
    }

    pub proof fn congruence<T>(self,b:System<T,A,V>,x:S,y:T,a:A)
        requires self.view(x)==b.view(y)
        ensures (self.see)(x)==(b.see)(y),
            self.view((self.step)(x,a))==b.view((b.step)(y,a))
    {
        let f=self.view(x);
        let g=b.view(y);
        assert(f(seq![])==self.read(x,seq![]) && g(seq![])==b.read(y,seq![]));
        assert(self.view((self.step)(x,a)) =~= b.view((b.step)(y,a))) by {
            assert forall |w:Seq<A>| #[trigger] self.read((self.step)(x,a),w)==#[trigger] b.read((b.step)(y,a),w) by {
                let v=seq![a]+w;
                assert(v[0]==a && v.drop_first() =~= w);
                assert(f(v)==self.read(x,v) && g(v)==b.read(y,v));
            }
        }
    }

    pub open spec fn simulates<T>(self,b:System<T,A,V>,r:spec_fn(S,T)->bool)->bool {
        forall |x:S,y:T| #[trigger] r(x,y) ==> (self.see)(x)==(b.see)(y)
            && forall |a:A| #[trigger] r((self.step)(x,a),(b.step)(y,a))
    }

    pub proof fn invariant<T>(self,b:System<T,A,V>,r:spec_fn(S,T)->bool,x:S,y:T,h:Seq<A>)
        requires self.simulates(b,r),r(x,y)
        ensures self.read(x,h)==b.read(y,h)
        decreases h.len()
    {
        if h.len()>0 {
            self.invariant(b,r,(self.step)(x,h[0]),(b.step)(y,h[0]),h.drop_first());
        }
    }

    pub proof fn equivalent<T>(self,b:System<T,A,V>,r:spec_fn(S,T)->bool)
        requires self.simulates(b,r)
        ensures forall |x:S,y:T| #[trigger] r(x,y) ==> self.view(x)==b.view(y)
    {
        assert forall |x:S,y:T| #[trigger] r(x,y) implies self.view(x)==b.view(y) by {
            assert(self.view(x) =~= b.view(y)) by {
                assert forall |h:Seq<A>| #[trigger] self.read(x,h)==#[trigger] b.read(y,h) by {self.invariant(b,r,x,y,h);}
            }
        }
    }
}
}
