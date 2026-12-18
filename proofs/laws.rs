//! A join must be least in the client’s independent order, and any change
//! must spend one of the domain’s finite levels. Representation equality
//! alone cannot certify advancement.
use vstd::prelude::*;
verus! {
pub trait Order<C>:Sized {
    open spec fn legal(self,env:C)->bool {true}
    spec fn le(self,env:C,rhs:Self)->bool;
    spec fn level(self,env:C)->nat;

    proof fn ordered(self,env:C,b:Self,c:Self)
        requires self.legal(env),b.legal(env),c.legal(env),
        ensures self.le(env,self),
            self.le(env,b) && b.le(env,self) <==> self==b,
            self.le(env,b) && b.le(env,c) ==> self.le(env,c),
            self.le(env,b) && self!=b ==> self.level(env)<b.level(env);
}

pub broadcast proof fn reflexive<C,T:Order<C>>(c:C,a:T)
    requires #[trigger] a.legal(c),
    ensures a.le(c,a),
{ a.ordered(c,a,a); }

impl<C,T:Order<C>> Order<C> for Option<T> {
    open spec fn legal(self,c:C)->bool { self.is_some() ==> self.unwrap().legal(c) }
    open spec fn le(self,c:C,b:Self)->bool {
        self.is_some() ==> b.is_some() && self.unwrap().le(c,b.unwrap())
    }
    open spec fn level(self,c:C)->nat { if let Some(t)=self {1+t.level(c)} else {0} }
    proof fn ordered(self,c:C,b:Self,d:Self) {
        if let Some(a)=self {a.ordered(c,b.unwrap_or(a),d.unwrap_or(a));}
    }
}

// A product compares equal-length tuples pointwise. Its rank increases
// when any coordinate advances and none retreats.
pub open spec fn levels<C,T:Order<C>>(c:C,v:Seq<T>)->nat
    decreases v.len(),
{
    if v.len()==0 {0} else {levels(c,v.drop_last())+v.last().level(c)}
}

impl<C,T:Order<C>> Order<C> for Seq<T> {
    open spec fn legal(self,c:C)->bool {
        forall|i:int| 0<=i<self.len() ==> #[trigger] self[i].legal(c)
    }
    open spec fn le(self,c:C,b:Self)->bool {
        self.len()==b.len() && forall|i:int| 0<=i<self.len() ==> #[trigger] self[i].le(c,b[i])
    }
    open spec fn level(self,c:C)->nat {levels(c,self)}

    proof fn ordered(self,c:C,b:Self,d:Self) {
        assert forall|i:int| #![trigger self[i].le(c,self[i])] #![trigger self[i].le(c,d[i])]
            0<=i<self.len() implies self[i].le(c,self[i])
            && (self.le(c,b) && b.le(c,d) ==> self[i].le(c,d[i])) by {
            self[i].ordered(c,if i<b.len(){b[i]}else{self[i]},if i<d.len(){d[i]}else{self[i]});
        }
        if self.le(c,b) {ordered_product(c,self,b);}
        if b.le(c,self) {ordered_product(c,b,self);}
    }
}

proof fn ordered_product<C,T:Order<C>>(c:C,a:Seq<T>,b:Seq<T>)
    requires a.legal(c),b.legal(c),a.le(c,b),
    ensures a==b || a.level(c)<b.level(c),
    decreases a.len(),
{
    if a.len()>0 {
        ordered_product(c,a.drop_last(),b.drop_last());
        a.last().ordered(c,b.last(),b.last());
        assert(b.drop_last().push(b.last()) =~= b);
    } else {assert(a =~= b);}
}

pub proof fn pointwise<C,T:Order<C>>(c:C,a:Seq<T>,b:Seq<T>,z:Seq<T>)
    requires a.len()==b.len(),a.len()==z.len(),
        forall|i:int| 0<=i<a.len() ==> #[trigger] least(c,a[i],b[i],z[i]),
    ensures least(c,a,b,z),
{
    assert forall|i:int| #![trigger a[i].le(c,z[i])] #![trigger b[i].le(c,z[i])] #![trigger z[i].legal(c)]
        0<=i<a.len() implies a[i].le(c,z[i]) && b[i].le(c,z[i]) && z[i].legal(c)
        by {assert(least(c,a[i],b[i],z[i]));}
    assert forall|t:Seq<T>| t.legal(c) && #[trigger] a.le(c,t) && b.le(c,t) implies z.le(c,t) by {
        assert forall|j:int| 0<=j<z.len() implies #[trigger] z[j].le(c,t[j]) by {
            assert(least(c,a[j],b[j],z[j]));
            assert(a[j].le(c,t[j]) && b[j].le(c,t[j]) && t[j].legal(c));
        }
    }
}

pub open spec fn least<C,T:Order<C>>(c:C,a:T,b:T,j:T)->bool {
    &&& j.legal(c) && a.le(c,j) && b.le(c,j)
    &&& forall|u:T| u.legal(c) && #[trigger] a.le(c,u) && b.le(c,u) ==> j.le(c,u)
}

pub open spec fn upper<C,T:Order<C>>(c:C,d:T,given:Set<T>)->bool {
    d.legal(c) && forall |x:T| #[trigger] given.contains(x) ==> x.legal(c) && x.le(c,d)
}

pub open spec fn summary<C,T:Order<C>>(c:C,d:T,given:Set<T>)->bool {
    upper(c,d,given) && forall |u:T| #[trigger] upper(c,u,given) ==> d.le(c,u)
}

pub proof fn extend<C,T:Order<C>>(c:C,a:T,given:Set<T>,incoming:T,b:T)
    requires summary(c,a,given),incoming.legal(c),least(c,a,incoming,b),
    ensures summary(c,b,given.insert(incoming)),
{
    let next=given.insert(incoming);
    assert forall |x:T| #[trigger] next.contains(x) implies x.legal(c) && x.le(c,b) by {
        if given.contains(x){x.ordered(c,a,b);}
    }
    assert forall |u:T| #[trigger] upper(c,u,next) implies b.le(c,u) by {
        assert forall |x:T| #[trigger] given.contains(x) implies x.legal(c) && x.le(c,u) by {
            assert(next.contains(x));
        }
        assert(next.contains(incoming));
        assert(upper(c,u,given));
    }
}

pub open spec fn advanced<C,T:Order<C>>(c:C,a:T,b:T,j:T,changed:bool)->bool {
    &&& least(c,a,b,j)
    &&& changed==!b.le(c,a) && changed==(a!=j)
    &&& changed ==> a.level(c)<j.level(c)
    &&& forall|s:Set<T>| #[trigger] summary(c,a,s) ==> summary(c,j,s.insert(b)) && (s.contains(b) ==> !changed)
}

pub broadcast proof fn strict<C,T:Order<C>>(c:C,a:T,b:T,j:T)
    requires a.legal(c),b.legal(c),#[trigger] least(c,a,b,j),
    ensures advanced(c,a,b,j,a!=j), a.le(c,b)==(j==b),
{
    a.ordered(c,j,a);
    b.ordered(c,j,b);
    assert forall|s:Set<T>| #[trigger] summary(c,a,s) implies summary(c,j,s.insert(b)) && (s.contains(b) ==> a==j) by {
        extend(c,a,s,b,j);
    }
}

pub proof fn join_laws<C,T:Order<C>>(env:C,a:T,b:T,c:T,d:T,same:T,ab:T,ba:T,bc:T,cd:T,l:T,r:T)
    requires a.legal(env),b.legal(env),c.legal(env),d.legal(env),
        least(env,a,a,same),least(env,a,b,ab),least(env,b,a,ba),least(env,b,c,bc),least(env,c,d,cd),
        least(env,ab,c,l),least(env,a,bc,r),
    ensures same==a,ab==ba,l==r,a.le(env,c) && b.le(env,d) ==> ab.le(env,cd),
        a.le(env,a), a.le(env,b) && b.le(env,a) <==> a==b,
        a.le(env,b) && b.le(env,c) ==> a.le(env,c),
{
    a.ordered(env,b,c);
    a.ordered(env,same,a);
    ab.ordered(env,ba,ab);
    a.ordered(env,c,cd);
    b.ordered(env,d,cd);
    a.ordered(env,ab,l);
    b.ordered(env,ab,l);
    b.ordered(env,bc,r);
    c.ordered(env,bc,r);
    l.ordered(env,r,l);
}
}
