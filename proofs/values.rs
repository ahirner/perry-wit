use crate::law::{least,Order};
verus! {
impl crate::adapters::TypeData {
    pub(crate) open spec fn atoms(&self,id:Ty) -> Seq<Ty> {
        if id==Ty::NEVER || id==Ty::BOTTOM { seq![] } else {
            match self.form(id) { TyKind::Union(span) => self.members(span), _=>seq![id] }
        }
    }
}
impl TypeTable {
    pub(crate) open spec fn atoms(&self,id:Ty) -> Seq<Ty> { self.data.atoms(id) }
    pub(crate) open spec fn envelope(&self,s:Seq<Ty>,x:Values) -> bool {
        forall |u:Values| #[trigger] x.le(u) <==>
            forall |i:int,v:Values| 0<=i<s.len() && #[trigger] self.form(s[i]).describes(s[i],v) ==> v.le(u)
    }
    proof fn enlarge(&self,s:Seq<Ty>,i:int,x:Values,v:Values,y:Values)
        requires 0<=i<s.len(), self.envelope(s.take(i),x), self.form(s[i]).describes(s[i],v), least(x,v,y),
        ensures self.envelope(s.take(i+1),y),
    {
        let p=s.take(i);
        let q=s.take(i+1);
        assert(q[i]==s[i]);
        assert forall |u:Values| #[trigger] y.le(u) <==>
            (forall |j:int,w:Values| 0<=j<q.len() && #[trigger] self.form(q[j]).describes(q[j],w) ==> w.le(u)) by {
            if y.le(u) {
                x.ordered(y,u); v.ordered(y,u);
                assert forall |j:int,w:Values| 0<=j<q.len() && #[trigger] self.form(q[j]).describes(q[j],w) implies w.le(u) by {
                    if j<i { assert(p[j]==q[j]); } else { assert(w==v); }
                }
            } else {
                if forall |j:int,w:Values| 0<=j<q.len() && #[trigger] self.form(q[j]).describes(q[j],w) ==> w.le(u) {
                    assert forall |j:int,w:Values| 0<=j<p.len() && #[trigger] self.form(p[j]).describes(p[j],w) implies w.le(u) by { assert(q[j]==p[j]); }
                    assert(x.le(u)); assert(v.le(u));
                }
            }
        }
    }
}
}
