verus! {
pub(super) trait Contents:Sized {
    spec fn empty(&self)->bool;
}
impl<K,V,H> Contents for std::collections::HashMap<K,V,H> {
    open spec fn empty(&self)->bool { self@==Map::empty() && vstd::std_specs::hash::hash_map_wf(self) }
}

pub(super) trait CacheModel:Sized {
    spec fn vacant(&self)->bool;
}
impl<S:Contents,K:Contents,V:Contents> CacheModel for Memo<S,K,V> {
    open spec fn vacant(&self)->bool {
        self.shapes.empty() && self.properties.empty() && self.projections.empty()
    }
}

pub(super) open spec fn reading(active:Option<Reader>,readers:Seq<Reader>)->bool {
    active.is_some() && readers.to_set().contains(active.unwrap())
}

pub(super) open spec fn sent<B:Marks>(a:Pending<B>,b:Pending<B>,r:Seq<Reader>)->bool {
    &&& b.ready()
    &&& b.paid()<=a.paid()+14*r.len()
    &&& b.cost()<=a.cost()+2*r.len()
    &&& b.live()==queued(a.live(),r)
    &&& b.notices()==a.notices()+r
}

pub(super) open spec fn coherent<C:Cache>(a:C,b:C,stale:bool)->bool {
    if stale {b.vacant()}else{b==a}
}

spec fn awake<L:Readers>(a:Dependency<L>,b:Dependency<L>,active:Option<Reader>)->bool {
    &&& b.readers.contents()==if reading(active,a.readers.contents()){seq![active.unwrap()]}else{seq![]}
    &&& reading(active,a.readers.contents()) ==> reading(active,b.readers.contents())
    &&& ordered(b.readers.contents())
    &&& b.projected==a.projected
    &&& b.delivery==a.delivery
}
}

verus! {
pub(super) struct Registered {
    pub(super) readers:Seq<Reader>,
    pub(super) projected:u16,
    pub(super) delivery:Delivery,
}

pub(super) open spec fn empty()->Registered {
    Registered{readers:seq![],projected:0,delivery:Delivery::Never}
}

impl<L:Readers> Dependency<L> {
    pub(super) closed spec fn state(self)->Registered {
        Registered{readers:self.readers.contents(),projected:self.projected,delivery:self.delivery}
    }
}

spec fn at<L:Readers>(x:Seq<Dependency<L>>,i:int)->Registered {
    if 0<=i<x.len(){x[i].state()}else{empty()}
}

pub(super) open spec fn current(site:Option<(InstanceId,Option<Point>)>,owner:InstanceId)->Reader {
    if let Some((id,Some(Point::Invocation(call))))=site {
        if id==owner {Reader::Callback(call)}else{Reader::Body(owner)}
    }else{Reader::Body(owner)}
}

impl<L:Readers,C> Subscriptions<L,C> {
    pub(super) closed spec fn dependency(self,f:Fact)->Registered {
        let (kind,i)=f.address();
        at(self.rows@[kind]@,i)
    }
    pub(super) closed spec fn evaluation(self)->u16 {self.evaluation}
    pub(super) closed spec fn site(self)->Option<(InstanceId,Option<Point>)> {self.active_site}
    pub(super) closed spec fn active(self)->Option<Reader> {
        match self.active_site {
            Some((owner,_))=>Some(current(self.active_site,owner)),
            None=>None,
        }
    }
    pub(super) closed spec fn memo(self)->C {self.cache}
    pub(super) open spec fn ready(self)->bool {
        usize::BITS==64 && forall|f:Fact| ordered(#[trigger] self.dependency(f).readers)
    }
    pub(super) closed spec fn replaced(self,b:Self)->bool {
        b==(Self {cache:b.cache,..self})
    }

    pub(super) proof fn kept(self,b:Self)
        requires self.ready(),self.replaced(b),
        ensures b.ready(),self.retains(b),self.memo()==b.memo() ==> self==b,
    {
        assert forall|f:Fact| self.dependency(f)==#[trigger] b.dependency(f) by {}
    }

    pub(super) open spec fn retains(self,b:Self)->bool { self.site()==b.site() && self.follows(b) }
    pub(super) open spec fn follows(self,b:Self)->bool {
        &&& self.evaluation()==b.evaluation() && self.active()==b.active()
        &&& forall|f:Fact| #[trigger] self.watches(f) ==> b.watches(f)
    }
    pub(super) open spec fn watches(self,f:Fact)->bool {
        let row=self.dependency(f);
        row.projected==self.evaluation() && reading(self.active(),row.readers)
    }
}

impl<L:Readers,C:Cache> Subscriptions<L,C> {
    pub(super) open spec fn preserves(self,b:Self)->bool {
        self.retains(b) && (self.memo()==b.memo() || b.memo().vacant())
    }
}

pub(super) open spec fn unchanged<L:Readers,C>(a:Subscriptions<L,C>,b:Subscriptions<L,C>,f:Fact)->bool {
    &&& a.evaluation()==b.evaluation()
    &&& b.site()==a.site() && b.active()==a.active()
    &&& forall|g:Fact| g!=f ==> #[trigger] b.dependency(g)==a.dependency(g)
}

pub(super) open spec fn assigned<L:Readers,C>(a:Subscriptions<L,C>,b:Subscriptions<L,C>,f:Fact)->bool {
    &&& unchanged(a,b,f)
    &&& b.memo()==a.memo()
}
}

verus! {
pub(super) open spec fn added<L:Readers,C>(a:Subscriptions<L,C>,b:Subscriptions<L,C>,f:Fact,owner:InstanceId,project:bool)->bool {
    let x=a.dependency(f);
    let y=b.dependency(f);
    &&& assigned(a,b,f)
    &&& b.ready()
    &&& y.delivery==x.delivery
    &&& y.readers.to_set()==x.readers.to_set().insert(current(a.site(),owner))
    &&& y.projected==if project {a.evaluation()}else{x.projected}
    &&& project && a.active()==Some(current(a.site(),owner)) ==> b.watches(f)
    &&& a.retains(b)
}
}

verus! {
pub(super) open spec fn marked<L:Readers,C:Cache,B:Marks>(a:Subscriptions<L,C>,b:Subscriptions<L,C>,p:Pending<B>,q:Pending<B>,f:Fact)->bool {
    let x=a.dependency(f);
    let y=b.dependency(f);
    &&& sent(p,q,x.readers)
    &&& unchanged(a,b,f)
    &&& b.ready()
    &&& y.delivery==x.delivery
    &&& y.readers==if reading(a.active(),x.readers) {seq![a.active().unwrap()]}else{seq![]}
    &&& a.retains(b)
    &&& coherent(a.memo(),b.memo(),a.watches(f))
}

proof fn retained<L:Readers,C:Cache>(a:Subscriptions<L,C>,b:Subscriptions<L,C>,f:Fact)
    requires a.ready(),unchanged(a,b,f),ordered(b.dependency(f).readers),
        a.watches(f) ==> b.watches(f),
    ensures b.ready(),a.retains(b),
{
    assert forall |g:Fact| #[trigger] a.watches(g) implies b.watches(g) by {
        if g!=f {assert(a.dependency(g)==b.dependency(g));}
    }
}
}
