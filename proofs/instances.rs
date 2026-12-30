verus! {
impl View for Calls {
    type V=IMap<(u32,usize),Edge>;
    closed spec fn view(&self)->Self::V {
        IMap::new(|k:(u32,usize)| k.0<self.0@.len() && k.1<self.0@[k.0 as int]@.len()
            && self.0@[k.0 as int]@[k.1 as int] is Some,
            |k:(u32,usize)| self.0@[k.0 as int]@[k.1 as int].unwrap())
    }
}

broadcast use vstd::std_specs::vec::lemma_vec_obeys_view_eq;
use vstd::std_specs::hash::hash_map_inv;
use crate::body::Summary;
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
        &&& self.items@.len()<=u32::MAX && self.known(c)
        &&& forall |s:(u32,usize)| self.edges@.contains_key(s) ==> (#[trigger] self.edges@[s].target).0<self.items@.len()
    }
    #[verifier::inline]
    pub(super) open spec fn graph(self,c:Code)->Graph {
        Graph {items:self.items@,edges:self.edges@,code:c}
    }
    pub(super) open spec fn roots(self)->bool { self.edges@==IMap::empty() && self.homes@==Map::empty() }
    pub(super) open spec fn valid_site(self,c:Code,i:int,j:int)->bool {
        0<=i<self.items@.len() && self.active@[i] && 0<=j<calls(c[self.items@[i].0 as int])
    }
}


pub(super) ghost struct Graph {
    pub(super) items:Seq<TemplateId>,
    pub(super) edges:IMap<(u32,usize),Edge>,
    pub(super) code:Code,
}
impl Graph {
    pub(super) open spec fn site(self,s:(u32,usize))->bool {
        s.0<self.items.len() && s.1<self.code[self.items[s.0 as int].0 as int].calls@.len()
    }
    pub(super) open spec fn covers(self,r:usize,x:spec_fn(u32)->bool)->bool {
        &&& forall |i:u32| i<r ==> #[trigger] x(i)
        &&& forall |s:(u32,usize)| self.site(s) && x(s.0) && #[trigger] self.edges.contains_key(s)
            ==> x(self.edges[s].target.0)
    }
    pub(super) open spec fn necessary(self,r:usize,i:u32)->bool {
        forall |m:spec_fn(u32)->bool| #[trigger] self.covers(r,m) ==> m(i)
    }
    pub(super) open spec fn reachable(self,r:usize,x:Seq<bool>)->bool {
        &&& x.len()==self.items.len()
        &&& self.covers(r,|i:u32|x[i as int])
        &&& forall |i:u32| i<x.len() && #[trigger] x[i as int] ==> self.necessary(r,i)
    }
    pub(super) open spec fn complete(self,x:Seq<bool>)->bool {
        forall |s:(u32,usize)| self.site(s) && x[s.0 as int] ==> #[trigger] self.edges.contains_key(s)
    }
}
pub(super) type Shapes=Seq<FramePlan>;
type Rank=Seq<usize>;
type Ports=(crate::TypeHandle,Seq<crate::TypeHandle>);
impl FramePlan {
    pub(super) open spec fn layout(self)->Ports {
        (self.result.storage,self.registers@.map_values(|v:crate::root::RegisterPlan|v.site.storage))
    }
}
type Partition=(u32,usize);
pub(super) type Label=(u32,Ports,nat);
pub(super) type Viewpoint=spec_fn(Seq<int>)->Option<Label>;
pub(super) open spec fn live<A>(a:Seq<A>,i:int)->bool {0<=i<a.len()}
impl FramePlan {
    pub(super) open spec fn safe(self,n:nat)->bool {
        forall |j:int| 0<=j<self.calls@.len() ==> #[trigger] self.calls@[j]<n
    }
    pub(super) open spec fn observation(self,c:Rank)->Rank {
        self.calls@.map_values(|k:usize|c[k as int])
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
pub(super) open spec fn observations(n:nat,at:spec_fn(int)->FramePlan)->crate::law::System<int,int,Option<Label>>{
    crate::law::System {
        see:|i:int| if 0<=i<n {Some((at(i).template.0,at(i).layout(),at(i).calls@.len()))}else{None},
        step:|i:int,j:int| if 0<=i<n && live(at(i).calls@,j) {at(i).calls@[j] as int}else{-1},
    }
}
impl Candidates {
    #[verifier::inline]
    pub(super) open spec fn graph(self)->bool{
        forall |i:int| live(self.items@,i) ==> (#[trigger] self.items@[i]).safe(self.items@.len())
    }
    pub(super) open spec fn group(self,c:Rank,i:int)->Partition { (self.items@[i].template.0,c[i]) }
    pub(super) open spec fn key(self,c:Rank,i:int)->(Partition,(Ports,Rank)){
        (self.group(c,i),(self.items@[i].layout(),self.items@[i].observation(c)))
    }
    pub(super) open spec fn canonical(self,c:Rank)->bool {
        forall |i:int| 0<=i<c.len() ==> {
            let r=#[trigger] c[i] as int;
            0<=r<=i && live(self.items@,r) && c[r]==r
        }
    }
    pub(super) open spec fn refines(self,c:Rank,d:Rank,n:nat)->bool {
        &&& d.len()==n && self.canonical(d)
        &&& forall |i:int,j:int| live(self.items@,i) && live(self.items@,j) && i<n && j<n ==>
            (#[trigger] d[i]==#[trigger] d[j])==(self.key(c,i)==self.key(c,j))
    }
    pub(super) open spec fn catalog(self,c:Rank,d:Rank,m:Map<Partition,Vec<usize>>)->bool {
        forall |p:Partition,i:usize| #![trigger m[p]@.contains(i)] #![trigger self.group(c,i as int),m.contains_key(p)]
        m.contains_key(p) && m[p]@.contains(i) <==>
        i<d.len() && d[i as int]==i && self.group(c,i as int)==p
    }

    pub(super) open spec fn system(self)->crate::law::System<int,int,Option<Label>> {
        observations(self.items@.len(),|i:int|self.items@[i])
    }
    pub(super) open spec fn view_at(self,i:int)->Viewpoint {self.system().view(i)}
    pub(super) open spec fn coarse(self,c:Rank)->bool {
        &&& c.len()==self.items@.len()
        &&& forall |i:int,j:int| live(self.items@,i) && live(self.items@,j) && self.view_at(i)==self.view_at(j) ==>
            #[trigger] c[i]==#[trigger] c[j]
        &&& self.canonical(c) || c==Seq::new(c.len(),|_:int|0usize)
    }
    pub(super) open spec fn stable(self,c:Rank)->bool {
        &&& self.refines(c,c,self.items@.len())
        &&& self.coarse(c)

    }
}

impl Candidates {
    proof fn distinguish(self,c:Rank,d:Rank)
        requires self.graph(),self.coarse(c),self.refines(c,d,self.items@.len())
        ensures self.coarse(d), c!=d ==> leaders(c).len()<leaders(d).len()
    {
        assert forall |i:int,j:int| live(self.items@,i) && live(self.items@,j) && self.view_at(i)==self.view_at(j)
            implies #[trigger] d[i]==#[trigger] d[j] by {
            let x=self.items@[i];
            let y=self.items@[j];
            let m=self.system();
            m.congruence(m,i,j,0);
            assert(x.observation(c) =~= y.observation(c)) by {
                assert forall |h:int| live(x.calls@,h) implies
                    c[#[trigger] x.calls@[h] as int]==c[y.calls@[h] as int] by {
                    m.congruence(m,i,j,h);
                }
            }
        }
        let m=leaders(c);
        let n=leaders(d);
        assert(m.subset_of(n)) by {
            assert forall |i| m.contains(i) implies n.contains(i) by {
                let r=d[i] as int;
                if live(self.items@,i) {assert(d[r]==d[i]); assert(c[r]==c[i]);}
            }
        }
        if c!=d {
            assert(m!=n) by {
                if m==n {
                    assert(c =~= d) by {
                        assert forall |i:int| 0<=i<c.len() implies #[trigger] c[i]==d[i] by {
                            if live(self.items@,i){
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

}
}
