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

impl<T:Order<()>> Order<()> for Option<T> {
    open spec fn legal(self,c:())->bool { self.is_some() ==> self.unwrap().legal(c) }
    open spec fn le(self,c:(),b:Self)->bool {
        self.is_some() ==> b.is_some() && self.unwrap().le(c,b.unwrap())
    }
    open spec fn level(self,c:())->nat { if let Some(t)=self {1+t.level(c)} else {0} }
    proof fn ordered(self,c:(),b:Self,d:Self) {
        if let Some(a)=self {a.ordered(c,b.unwrap_or(a),d.unwrap_or(a));}
    }
}

pub open spec fn least<C,T:Order<C>>(c:C,a:T,b:T,j:T)->bool {
    &&& j.legal(c) && a.le(c,j) && b.le(c,j)
    &&& forall|u:T| u.legal(c) && #[trigger] a.le(c,u) && b.le(c,u) ==> j.le(c,u)
}

pub proof fn absorbs<C,T:Order<C>>(c:C,a:T,b:T,j:T)
    requires a.legal(c),b.legal(c),least(c,a,b,j),
    ensures b.le(c,a)==(j==a),
{ a.ordered(c,j,a); }

pub open spec fn upper<T:Order<()>>(d:T,given:Set<T>)->bool {
    d.legal(()) && forall |x:T| #[trigger] given.contains(x) ==> x.legal(()) && x.le((),d)
}

pub open spec fn summary<T:Order<()>>(d:T,given:Set<T>)->bool {
    upper(d,given) && forall |u:T| #[trigger] upper(u,given) ==> d.le((),u)
}

pub proof fn extend<T:Order<()>>(a:T,given:Set<T>,incoming:T,b:T)
    requires summary(a,given),incoming.legal(()),least((),a,incoming,b),
    ensures summary(b,given.insert(incoming)),
{
    let next=given.insert(incoming);
    assert forall |x:T| #[trigger] next.contains(x) implies x.legal(()) && x.le((),b) by {
        if given.contains(x){x.ordered((),a,b);}
    }
    assert forall |u:T| #[trigger] upper(u,next) implies b.le((),u) by {
        assert forall |x:T| #[trigger] given.contains(x) implies x.legal(()) && x.le((),u) by {
            assert(next.contains(x));
        }
        assert(next.contains(incoming));
        assert(upper(u,given));
    }
}

pub open spec fn advanced<T:Order<()>>(a:T,b:T,j:T,changed:bool)->bool {
    &&& least((),a,b,j)
    &&& changed==!b.le((),a) && changed==(a!=j)
    &&& changed ==> a.level(())<j.level(())
    &&& forall|s:Set<T>| #[trigger] summary(a,s) ==> summary(j,s.insert(b)) && (s.contains(b) ==> !changed)
}

pub proof fn strict<T:Order<()>>(a:T,b:T,j:T)
    requires a.legal(()),b.legal(()),least((),a,b,j),
    ensures advanced(a,b,j,a!=j),
{
    a.ordered((),j,a);
    assert forall|s:Set<T>| #[trigger] summary(a,s) implies summary(j,s.insert(b)) && (s.contains(b) ==> a==j) by {
        extend(a,s,b,j);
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
