verus! {
broadcast use vstd::std_specs::vec::lemma_vec_obeys_view_eq;
use crate::dependencies::subset;
use vstd::std_specs::hash::hash_map_inv;
type Code=Seq<Summary>;
pub(super) open spec fn calls(b:Summary)->nat {b.calls@.len()}
impl Frames {
    pub(super) open spec fn known(self,c:Code)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> {
            let k=(#[trigger] self.items@[i]).index() as int;
            k<c.len()
        }
    }


    pub(super) open spec fn wired(self,c:Code)->bool {
        &&& self.items@.len()<=u32::MAX && self.known(c) && hash_map_inv(&self.targets)
        &&& forall |s:(u32,usize)| self.targets@.contains_key(s) ==> (#[trigger] self.targets@[s]).0<self.items@.len()
    }
    pub(super) open spec fn free(self,c:Code,r:usize,i:int,j:int,x:Seq<bool>)->bool {
        &&& x.len()==self.items@.len()
        &&& forall |k:int| 0<=k<r ==> !#[trigger] x[k]
        &&& forall |u:u32,v:usize| (u<i || (u==i && v<j)) && v<c[self.items@[u as int].0 as int].calls@.len()
            && #[trigger] self.targets@.contains_key((u,v))
            ==> (x[self.targets@[(u,v)].0 as int] ==> x[u as int])
    }
    pub(super) open spec fn reachable(self,c:Code,r:usize,x:Seq<bool>)->bool {
        let n=self.items@.len() as int;
        let y=x.map_values(|v:bool|!v);
        self.free(c,r,n,0,y) && forall |z:Seq<bool>| #[trigger] self.free(c,r,n,0,z) ==> subset(z,y)
    }
    spec fn state(self,c:Code,r:usize,i:int,j:int,d:Dependencies)->bool {
        &&& d.valid() && d.size()==self.items@.len()
        &&& forall |m:Seq<bool>| #![trigger d.admits(m)] #![trigger self.free(c,r,i,j,m)] d.admits(m) <==> self.free(c,r,i,j,m)
    }
    pub(super) open spec fn roots(self)->bool { self.targets@==Map::empty() && self.homes@==Map::empty() }
    pub(super) open spec fn valid_site(self,c:Code,i:int,j:int)->bool {
        0<=i<self.items@.len() && self.active@[i] && 0<=j<calls(c[self.items@[i].0 as int])
    }
}

impl View for crate::TypeHandle { type V=Self; open spec fn view(&self)->Self{*self} }
type Shapes=Seq<Option<Layout>>;
type Rank=Seq<usize>;
type Ports=Seq<crate::TypeHandle>;
type Partition=(u32,usize);
pub(super) type Label=(u32,Ports,nat);
pub(super) type Viewpoint=spec_fn(Seq<int>)->Option<Label>;
pub(super) open spec fn live(a:Shapes,i:int)->bool {0<=i<a.len() && a[i].is_some()}
impl Layout {
    pub(super) open spec fn safe(self,n:nat)->bool {
        forall |j:int| 0<=j<self.calls@.len() ==> #[trigger] self.calls@[j]<n
    }
    pub(super) open spec fn observation(self,c:Rank)->(Ports,Rank) {
        (self.ports@,self.calls@.map_values(|k:usize|c[k as int]))
    }
}
proof fn leader_bound(c:Rank)
    ensures leaders(c).len()<=c.len()
{
    vstd::set_lib::lemma_int_range(0,c.len() as int);
    vstd::set_lib::lemma_len_subset(leaders(c),vstd::set_lib::set_int_range(0,c.len() as int));
}
spec fn leaders(c:Rank)->Set<int>{
    vstd::set_lib::set_int_range(0,c.len() as int).filter(|i:int| c[i]==i)
}
impl Frames {
    pub(super) open spec fn graph(self,a:Shapes)->bool{
        &&& self.items@.len()==a.len() && self.active@.len()==a.len()
        &&& forall |i:int| 0<=i<a.len() ==> {
            let x=#[trigger] a[i];
            &&& x.is_some()==self.active@[i]
            &&& x matches Some(l) ==> l.safe(a.len()) &&
                forall |j:int| 0<=j<l.calls@.len() ==> live(a,#[trigger] l.calls@[j] as int)
        }
    }
    pub(super) open spec fn group(self,c:Rank,i:int)->Partition { (self.items@[i].0,c[i]) }
    pub(super) open spec fn key(self,a:Shapes,c:Rank,i:int)->(Partition,(Ports,Rank)){
        (self.group(c,i),a[i].unwrap().observation(c))
    }
    pub(super) open spec fn canonical(self,a:Shapes,c:Rank)->bool {
        forall |i:int| 0<=i<c.len() ==> {
            let r=#[trigger] c[i] as int;
            if a[i] is Some {0<=r<=i && live(a,r) && c[r]==r} else {r==0}
        }
    }
    pub(super) open spec fn refines(self,a:Shapes,c:Rank,d:Rank,n:nat)->bool {
        &&& d.len()==n && self.canonical(a,d)
        &&& forall |i:int,j:int| live(a,i) && live(a,j) && i<n && j<n ==>
            (#[trigger] d[i]==#[trigger] d[j])==(self.key(a,c,i)==self.key(a,c,j))
    }
    pub(super) open spec fn catalog(self,c:Rank,d:Rank,m:Map<Partition,Vec<usize>>)->bool {
        forall |p:Partition,i:usize| #![trigger m[p]@.contains(i)] #![trigger self.group(c,i as int),m.contains_key(p)]
        m.contains_key(p) && m[p]@.contains(i) <==>
        i<d.len() && self.active@[i as int] && d[i as int]==i && self.group(c,i as int)==p
    }

    /// The observable ABI at a finite path of source call sites.
    pub(super) open spec fn trace(self,a:Shapes,i:int,w:Seq<int>)->Option<Label> decreases w.len() {
        if !live(a,i){None} else {
        let x=a[i].unwrap();
        if w.len()==0 {Some((self.items@[i].0,x.ports@,x.calls@.len()))}
        else if 0<=w[0]<x.calls@.len() {self.trace(a,x.calls@[w[0]] as int,w.drop_first())}
        else {None}}
    }
    pub(super) open spec fn view_at(self,a:Shapes,i:int)->Viewpoint {
        |w:Seq<int>| self.trace(a,i,w)
    }
    pub(super) open spec fn coarse(self,a:Shapes,c:Rank)->bool {
        &&& c.len()==a.len()
        &&& forall |i:int,j:int| live(a,i) && live(a,j) && self.view_at(a,i)==self.view_at(a,j) ==>
            #[trigger] c[i]==#[trigger] c[j]
        &&& self.canonical(a,c) || c==Seq::new(c.len(),|_:int|0usize)
    }
    pub(super) open spec fn quotient(self,a:Shapes,c:Rank)->bool {
        &&& self.refines(a,c,c,a.len())
        &&& self.coarse(a,c)
        &&& forall |i:int,j:int| live(a,i) && live(a,j) && #[trigger] c[i]==#[trigger] c[j] ==>
            self.view_at(a,i)==self.view_at(a,j)
    }
}

impl Frames {
    proof fn distinguish(self,a:Shapes,c:Rank,d:Rank)
        requires self.graph(a),self.coarse(a,c),self.refines(a,c,d,a.len())
        ensures self.coarse(a,d), c!=d ==> leaders(c).len()<leaders(d).len()
    {
        assert forall |i:int,j:int| live(a,i) && live(a,j) && self.view_at(a,i)==self.view_at(a,j)
            implies #[trigger] d[i]==#[trigger] d[j] by {
            let x=a[i].unwrap();
            let y=a[j].unwrap();
            let f=self.view_at(a,i);
            let g=self.view_at(a,j);
            crate::law::suffix(f,g,0);
            assert(f(seq![])==self.trace(a,i,seq![]) && g(seq![])==self.trace(a,j,seq![]));
            assert(x.observation(c).1 =~= y.observation(c).1) by {
                assert forall |h:int| 0<=h<x.calls@.len() implies
                  c[#[trigger] x.calls@[h] as int]==c[y.calls@[h] as int] by {
                    let p=x.calls@[h] as int;
                    let q=y.calls@[h] as int;
                    crate::law::suffix(self.view_at(a,i),self.view_at(a,j),h);
                    assert(self.view_at(a,p) =~= self.view_at(a,q)) by {
                        assert forall |u:Seq<int>| #[trigger] self.trace(a,p,u)==self.trace(a,q,u) by {
                            let w=seq![h]+u;
                            assert(w.drop_first() =~= u);
                            assert(f(w)==self.trace(a,i,w) && g(w)==self.trace(a,j,w));
                            assert(w[0]==h);
                        }
                    }
                }
            }
        }
        let m=leaders(c);
        let n=leaders(d);
        assert(m.subset_of(n)) by {
            assert forall |i| m.contains(i) implies n.contains(i) by {
                let r=d[i] as int;
                if live(a,i) {assert(d[r]==d[i]); assert(c[r]==c[i]);}
            }
        }
        if c!=d {
            assert(m!=n) by {
                if m==n {
                    assert(c =~= d) by {
                        assert forall |i:int| 0<=i<c.len() implies #[trigger] c[i]==d[i] by {
                            if live(a,i){
                                let r=d[i] as int;
                                assert(n.contains(r));
                                assert(c[r]==c[i]);
                            }
                        }
                    }
                }
            }
            assert(exists |i| n.contains(i) && !m.contains(i)) by { if n.subset_of(m) { assert(m =~= n); } }
            m.lemma_subset_not_in_lt(n,choose|i| n.contains(i) && !m.contains(i));
        }
    }

    proof fn simulate(self,a:Shapes,c:Rank,i:int,j:int,w:Seq<int>)
        requires self.graph(a),self.refines(a,c,c,a.len()),live(a,i),live(a,j),c[i]==c[j]
        ensures self.trace(a,i,w)==self.trace(a,j,w)
        decreases w.len()
    {
        let x=a[i].unwrap();
        let y=a[j].unwrap();
        assert(self.key(a,c,i)==self.key(a,c,j));
        assert(x.observation(c).1.len()==x.calls@.len());
        assert(y.observation(c).1.len()==y.calls@.len());
        assert(x.calls@.len()==y.calls@.len());
        if w.len()>0 && 0<=w[0]<x.calls@.len() {
            assert(live(a,x.calls@[w[0]] as int) && live(a,y.calls@[w[0]] as int));
            assert(x.observation(c).1[w[0]]==y.observation(c).1[w[0]]);
            self.simulate(a,c,x.calls@[w[0]] as int,y.calls@[w[0]] as int,w.drop_first());
        }
    }
    proof fn complete(self,a:Shapes,c:Rank)
        requires self.graph(a),self.refines(a,c,c,a.len()),self.coarse(a,c)
        ensures self.quotient(a,c)
    {
        assert forall |i:int,j:int| live(a,i) && live(a,j) && #[trigger] c[i]==#[trigger] c[j] implies
            self.view_at(a,i)==self.view_at(a,j) by {
            assert(self.view_at(a,i) =~= self.view_at(a,j)) by {
                assert forall |w:Seq<int>| #[trigger] self.trace(a,i,w)==self.trace(a,j,w) by {self.simulate(a,c,i,j,w);}
            }
        }
    }
}
}
