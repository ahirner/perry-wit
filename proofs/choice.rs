verus! {
// Each ordinal denotes one converted path in lexicographic order on this input.
spec fn follows(a: Seq<int>, n: int, b: Seq<int>, m: int) -> bool {
    n < a.len() ==> forall |i:int| 0 <= i < m ==> #[trigger] b[i] < a[n]
}

impl PathOrder {
    spec fn compares(self, a: Seq<int>, n: int, b: Seq<int>, m: int, k: int) -> bool {
        &&& 0 <= k <= n <= a.len() && k <= m <= b.len()
        &&& a.take(k) == b.take(k)
        &&& match self {
            Self::Equal => k == n && k == m,
            Self::LeftPrefix => k == n && k < m,
            Self::RightPrefix => k < n && k == m,
            Self::LeftFirst => k < n && k < m && a[k] < b[k],
            Self::RightFirst => k < n && k < m && b[k] < a[k],
        }
    }
}

type Arena = Seq<Change>;

type Rank = spec_fn(Edge) -> int;
spec fn child(c: Option<Change>) -> Option<Edge> {
    match c { Some(Change::Child(edge)) => Some(edge), _ => None }
}
impl Edits {
    spec fn valid(self,t:Arena) -> bool { 1 <= self.0@ <= t.len()+1 }
    spec fn get(self,t:Arena) -> Option<Change> {
        if self.0@ > 1 { Some(t[self.0@-2]) } else { None }
    }
    spec fn top(self,t:Arena) -> Option<Edge> { child(self.get(t)) }
}
spec fn links(t:Arena, i:int, c:Change) -> bool {
    c matches Change::Child(e) ==> {
        &&& 1 < e.edits.0@ <= i+1
        &&& 1 <= e.previous.0@ <= i+1
        &&& e.previous.0@ > 1 ==> (e.previous.top(t) matches Some(p) && p.index < e.index)
    }
}
spec fn built(t:Arena) -> bool {
    forall |i:int| 0 <= i < t.len() ==> links(t,i,#[trigger] t[i])
}

impl Edits {
    spec fn at(self,t:Arena,i:u32) -> Option<Edge> decreases self.0@ {
        match self.top(t) {
            Some(e) if e.index == i => Some(e),
            Some(e) if i < e.index && e.previous.0@ < self.0@ => e.previous.at(t,i),
            _ => None,
        }
    }

    spec fn later(self,t:Arena,r:Rank,k:Edge) -> bool {
        exists |i:u32| #[trigger] self.at(t,i) matches Some(e) && r(k) < r(e)
    }
}

spec fn key(a:Option<Edge>,b:Option<Edge>) -> Option<Edge> {
    if a is Some { a } else { b }
}
spec fn below(t:Arena,r:Rank,x:Edits,y:Edits,i:u32,d:PathOrder) -> bool
    decreases x.0@ + y.0@,0int
{
    match (x.at(t,i),y.at(t,i)) {
        (Some(l),Some(h)) => l.edits.0@ < x.0@ && h.edits.0@ < y.0@ && priority(t,r,l.edits,h.edits,d),
        (Some(_),None) => d is RightPrefix,
        (None,Some(_)) => d is LeftPrefix,
        _ => d is Equal,
    }
}

// Choose by logical key, independently of the order in which the graph was parsed.
spec fn priority(t:Arena,r:Rank,x:Edits,y:Edits,out:PathOrder) -> bool
    decreases x.0@ + y.0@,1int
{
    if x.0@ == y.0@ { out is Equal }
    else if x.0@ == 1 { out is LeftPrefix }
    else if y.0@ == 1 { out is RightPrefix }
    else {
        ||| (out is Equal && (forall |i:u32| #[trigger] below(t,r,x,y,i,PathOrder::Equal)))
        ||| exists |k:Edge,d:PathOrder| {
            &&& key(x.at(t,k.index),y.at(t,k.index)) == Some(k)
            &&& !(d is Equal) && below(t,r,x,y,k.index,d)
            &&& forall |i:u32| #[trigger] key(x.at(t,i),y.at(t,i)) matches Some(h) && r(h)<r(k)
                ==> below(t,r,x,y,i,PathOrder::Equal)
            &&& out == #[trigger] d.with_suffix(x.later(t,r,k),y.later(t,r,k))
        }
    }
}

spec fn furthest(t:Arena,r:Rank,x:Edits,a:Edits,last:Option<Edge>) -> bool {
    &&& last matches Some(p) ==> x.at(t,p.index) == Some(p) && a.at(t,p.index) is None
    &&& forall |i:u32| #[trigger] x.at(t,i) is Some && a.at(t,i) is None
        ==> (last matches Some(p) && r(x.at(t,i)->0) <= r(p))
}

spec fn earliest(t:Arena,r:Rank,x:Edits,y:Edits,a:Edits,b:Edits,first:Option<Edge>,d:PathOrder) -> bool {
    &&& first matches Some(k) ==> key(x.at(t,k.index),y.at(t,k.index)) == Some(k)
        && a.at(t,k.index) is None && b.at(t,k.index) is None
        && !(d is Equal) && below(t,r,x,y,k.index,d)
    &&& forall |i:u32| #![trigger x.at(t,i)] #![trigger y.at(t,i)] #![trigger a.at(t,i)] #![trigger b.at(t,i)] {
        let l = a.at(t,i);
        let h = b.at(t,i);
        if l is Some || h is Some { l == x.at(t,i) && h == y.at(t,i) }
        else {
            key(x.at(t,i),y.at(t,i)) is Some
                && !(first matches Some(k) && r(k) <= r(key(x.at(t,i),y.at(t,i))->0)) ==> below(t,r,x,y,i,PathOrder::Equal)
        }
    }
}

use crate::native::visits;
type Arms = Seq<[u32; 2]>;

struct Choices {
    accepts: spec_fn(u32) -> Set<Edits>,
    rank: spec_fn(Edits) -> nat,
    name: spec_fn(Node) -> nat,
    tag: u32,
    text: Seq<u8>,
    literal: spec_fn(u32) -> Seq<u8>,
    token: IntegerToken,
}

trait Judgments {
    spec fn choices(&self) -> Choices;
    spec fn tested(&self) -> Seq<u32>;
}

impl Choices {
    spec fn matches_literal(self, detail:u32) -> bool {
        detail == 0 || self.text =~= (self.literal)(detail)
    }

    spec fn scalar(self, kind:u32, detail:u32, t:Arena, out:Option<Edits>) -> bool {
        use crate::{native::Repr, schema::expected_slot};
        let slot = expected_slot(kind,detail,self.tag);
        &&& out matches Some(e) ==> e.valid(t) && Repr::storage(kind,detail) == slot
        &&& match slot {
            None => out is None,
            Some(Repr::Integer(domain)) => match out {
                Some(e) => e.get(t) matches Some(Change::Integer{bits,signed})
                    && signed == (domain.limits().lower < 0) && self.token.decoded(signed,Some(bits)),
                None => self.token.decoded((domain.limits().lower < 0),None),
            },
            Some(repr) => {
                &&& repr.can_store(self.tag,false)
                &&& (out is Some) == (!(repr is Ref) || self.matches_literal(detail))
                &&& out matches Some(e) ==> e.0@ == 1
            }
        }
    }

    spec fn order(self) -> Rank {
        |e:Edge| if e.key.addr()==0 { e.index as int } else { u32::MAX + 1 + (self.name)(e.key) }
    }

    spec fn score(self, e:Edits) -> nat {
        if e.0@ == 1 { 0 } else { (self.rank)(e) + 1 }
    }

    spec fn candidate(self, arms:Arms, n:int, e:Edits) -> bool {
        exists |i:int| 0 <= i < n && (self.accepts)((#[trigger] arms[i])[1]).contains(e)
    }

    spec fn ordered(self, arms:Arms, t:Arena) -> bool {
        forall |u:Arena, x:Edits, y:Edits, d:PathOrder|
            u.is_prefix_of(t) && x.valid(u) && y.valid(u)
            && self.candidate(arms,arms.len() as int,x) && self.candidate(arms,arms.len() as int,y)
            && #[trigger] priority(u,self.order(),x,y,d)
            ==> ((d is LeftFirst || d is LeftPrefix) == (self.score(x) < self.score(y)))
    }

    spec fn selects(self, arm: u32, result: Option<Edits>) -> bool {
        &&& result matches Some(r) ==> (self.accepts)(arm).contains(r)
        &&& forall |v| #[trigger] (self.accepts)(arm).contains(v) ==> (result matches Some(r) && self.score(r) <= self.score(v))
    }

    spec fn classified(self, arms: Arms, head: Option<u32>) -> bool {
        forall |i:int| 0 <= i < arms.len() && (self.accepts)((#[trigger] arms[i])[1]) != Set::empty() ==> Some(arms[i][0]) == head
    }

    spec fn wins(self, arms: Arms, n: int, result: Option<Edits>, t:Arena) -> bool {
        &&& result matches Some(r) ==> r.valid(t) && self.candidate(arms,n,r)
        &&& forall |i:int, v| 0 <= i < n && #[trigger] (self.accepts)(arms[i][1]).contains(v)
            ==> (result matches Some(r) && ((v.0@ == 1 || self.ordered(arms,t)) ==> self.score(r) <= self.score(v)))
    }
}

}
