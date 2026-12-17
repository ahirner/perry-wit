use crate::{memo::Slices, sorted::Order as _,worklist::{queued,membership},subscriptions::{added,current}};
verus! {
proof fn next_key(v:Seq<Key>,i:int)
    requires 0<=i<v.len(),
    ensures v.take(i+1).drop_last()==v.take(i),v.take(i+1).last()==v[i],
{}
}

verus! {
pub(super) struct Scope { kind:Inventory, unknown:Option<Key>, roots:Set<OriginId> }
struct Answer { keys:Seq<Key>, probes:nat }

impl Scope {
    // Every successful read also offers a key. Each source makes one
    // terminating probe, a request, a subscription and a row lookup.
    spec fn cost(self,reads:&Scan,sources:nat)->nat {
        2*reads.probes()+2*sources+self.unknown.is_some() as nat
    }

    spec fn selected(self,g:State,s:OriginId)->InventoryId { find(g.index,(s,self.kind)).unwrap() }
    spec fn row(self,g:State,s:OriginId)->Seq<Key> { g.rows[self.selected(g,s).0 as int].local }
    spec fn watched<L:Readers,C>(self,g:State,r:Subscriptions<L,C>,s:OriginId)->bool {
        find(g.index,(s,self.kind)).is_some() && r.watches(Fact::Inventory(self.selected(g,s)))
    }

    // Observations are ordered by source, then by first occurrence in that source.
    spec fn read(self,g:State,ids:Seq<OriginId>)->Answer
        decreases ids.len(),
    {
        if ids.len()==0 {
            match self.unknown {
                Some(k)=>Answer{keys:seq![k],probes:1},
                None=>Answer{keys:seq![],probes:0},
            }
        } else {
            let prev=self.read(g,ids.drop_last());
            let keys=self.row(g,ids.last());
            Answer{keys:queued(prev.keys,keys),probes:prev.probes+4+2*keys.len()}
        }
    }

    spec fn same(self,g:State,z:State,ids:Seq<OriginId>)->bool {
        forall|i:int|0<=i<ids.len() ==> self.row(g,#[trigger] ids[i])==self.row(z,ids[i])
    }

    proof fn stable(self,g:State,z:State,ids:Seq<OriginId>)
        requires self.same(g,z,ids),
        ensures self.read(g,ids)==self.read(z,ids),
        decreases ids.len(),
    {
        if ids.len()>0 {
            assert forall|i:int|0<=i<ids.drop_last().len() implies
                self.row(g,#[trigger] ids.drop_last()[i])==self.row(z,ids.drop_last()[i]) by {assert(ids.drop_last()[i]==ids[i]);}
            self.stable(g,z,ids.drop_last());
        }
    }
}

pub(super) closed spec fn scope(u:Universe,kind:Inventory,m:Members,unknown:Option<Key>)->Scope {
    Scope{kind,unknown,roots:walk::support(u,m)}
}

impl crate::sorted::Order for OriginId {
    open spec fn ordinal(self)->int {self.0 as int}
}

pub(super) closed spec fn can_read<H:CatalogModel>(h:&H,reader:InstanceId,m:Members)->bool {
    let v=h.sources();
    let roots=walk::support(v.sets,m);
    &&& access(h) && h.subscriptions().active()==Some(current(h.subscriptions().site(),reader))
    &&& walk::within(v.sets,m,27)
    &&& forall|s:OriginId| #[trigger] roots.contains(s) ==> s.0<v.objects.len()
    &&& h.graph()@.rows.len()+roots.len()<=u32::MAX as nat+1
}

impl Scope {
    spec fn progress<H:CatalogModel>(self,start:&H,h:&H,w:Walk,ids:Seq<OriginId>,keys:Seq<Key>,work:nat)->bool {
        let u=start.sources().sets;
        let g=h.graph()@;
        &&& access(h) && h.sources()==start.sources()
        &&& start.subscriptions().preserves(h.subscriptions())
        &&& start.graph()@.rows.is_prefix_of(g.rows)
        &&& g.rows.len()<=start.graph()@.rows.len()+ids.len()
        &&& w.ready(u) && w.probes()<=ids.len()
        &&& crate::sorted::ordered(ids) && ids.no_duplicates()
        &&& forall|s:OriginId| #[trigger] w.has(u,s)==(self.roots.contains(s) && !ids.contains(s))
        &&& forall|i:int|0<=i<ids.len() ==> self.roots.contains(#[trigger] ids[i]) && self.watched(g,h.subscriptions(),ids[i])
            && forall|s:OriginId| #[trigger] w.has(u,s) ==> ids[i].0<s.0
        &&& self.read(g,ids)==Answer{keys,probes:work}
    }

    proof fn ready_for<H:CatalogModel>(self,start:&H,h:&H,w:Walk,ids:Seq<OriginId>,keys:Seq<Key>,work:nat,s:OriginId)
        requires self.progress(start,h,w,ids,keys,work),w.has(h.sources().sets,s),
            start.graph()@.rows.len()+self.roots.len()<=u32::MAX as nat+1,
        ensures h.graph().room(),
    {
        assert(ids.to_set().insert(s).subset_of(self.roots)) by {
            assert forall|x:OriginId|ids.to_set().insert(s).contains(x) implies self.roots.contains(x) by {
                if x!=s {assert(ids.contains(x));let i=ids.index_of(x);assert(ids[i]==x);}
            }
        }
        ids.unique_seq_to_set();
        assert(!ids.to_set().contains(s));
        vstd::set_lib::lemma_len_subset(ids.to_set().insert(s),self.roots);
    }
}
}

verus! {
impl Scope {
    proof fn step<H:CatalogModel>(self,start:&H,a:&H,b:&H,z:&H,reader:InstanceId,
        w:Walk,next:Walk,ids:Seq<OriginId>,keys:Seq<Key>,work:nat,s:OriginId,id:InventoryId)
        requires self.progress(start,a,w,ids,keys,work),
            start.subscriptions().active()==Some(current(start.subscriptions().site(),reader)),
            w.took(next,a.sources().sets,Some(s)),
            requested(a,b,(s,self.kind),id),
            z.graph()==b.graph(),z.sources()==b.sources(),z.worklist()==b.worklist(),
            added(b.subscriptions(),z.subscriptions(),Fact::Inventory(id),reader,true),
        ensures self.progress(start,z,next,ids.push(s),queued(keys,z.graph().local(id)),work+4+2*z.graph().local(id).len()),
    {
        let v=a.sources().sets;
        let g=a.graph()@;
        let h=z.graph()@;
        let more=ids.push(s);
        assert forall|i:int|0<=i<ids.len() implies
            self.row(g,#[trigger] ids[i])==self.row(h,ids[i]) && self.watched(h,z.subscriptions(),ids[i]) by {
            assert(self.selected(g,ids[i])==self.selected(h,ids[i]));
        }
        self.stable(g,h,ids);
        assert(more.drop_last() =~= ids);
        inserted(ids,s,more);
        assert forall|i:int,j:int|0<=i<j<more.len() implies #[trigger] more[i].ordinal()<#[trigger] more[j].ordinal() by {
            if j<ids.len(){assert(more[j]==ids[j] && ids[i].ordinal()<ids[j].ordinal());}
        }
        assert forall|i:int|0<=i<more.len() implies self.roots.contains(#[trigger] more[i]) &&
            self.watched(h,z.subscriptions(),more[i]) && forall|p:OriginId| #[trigger] next.has(v,p) ==> more[i].0<p.0 by {
            if i<ids.len(){assert(more[i]==ids[i]);}
        }
        assert forall|x:OriginId| #[trigger] next.has(v,x)==(self.roots.contains(x) && !more.contains(x)) by {
            assert(more.contains(x)==more.to_set().contains(x));
        }
    }
}
}

verus! {
impl Scope {
    spec fn approved<L:Readers,C>(self,g:State,r:Subscriptions<L,C>,ids:Seq<OriginId>)->bool {
        &&& crate::sorted::ordered(ids) && ids.to_set()==self.roots
        &&& forall|s:OriginId| #[trigger] self.roots.contains(s) ==> self.watched(g,r,s)
    }
    spec fn answers<L:Readers,C>(self,g:State,r:Subscriptions<L,C>,keys:Seq<Key>)->bool {
        exists|ids:Seq<OriginId>| #[trigger] self.approved(g,r,ids) && keys==self.read(g,ids).keys
    }

    pub(super) closed spec fn gathered<H:CatalogModel>(self,start:&H,z:&H,keys:Seq<Key>)->bool {
        &&& access(z) && z.sources()==start.sources()
        &&& start.subscriptions().preserves(z.subscriptions())
        &&& start.graph()@.rows.is_prefix_of(z.graph()@.rows)
        &&& z.graph()@.rows.len()<=start.graph()@.rows.len()+self.roots.len()
        &&& self.answers(z.graph()@,z.subscriptions(),keys)
    }

    proof fn completed<H:CatalogModel>(self,start:&H,h:&H,w:Walk,ids:Seq<OriginId>,keys:Seq<Key>,work:nat,last:Walk)
        requires self.progress(start,h,w,ids,keys,work),
            w.took(last,h.sources().sets,None),
        ensures self.gathered(start,h,keys),
            self.read(h.graph()@,ids).probes==work,last.probes()<=self.roots.len()+1,
    {
        let v=h.sources().sets;
        assert forall|s:OriginId| self.roots.contains(s) <==> ids.to_set().contains(s) by {
            assert(!w.has(v,s));
            if ids.contains(s){let i=ids.index_of(s);assert(ids[i]==s);}
        }
        assert(ids.to_set() =~= self.roots);
        ids.unique_seq_to_set();
        assert forall|s:OriginId| #[trigger] self.roots.contains(s) implies self.watched(h.graph()@,h.subscriptions(),s) by {
            assert(ids.contains(s)); let i=ids.index_of(s); assert(ids[i]==s);
        }
        assert(self.approved(h.graph()@,h.subscriptions(),ids));
    }
}
}

verus! {
impl Scope {
    spec fn reports(self,p:Problem,g:State,s:OriginId,k:Key)->bool {
        p.necessary(self.selected(g,s).0 as int,k)
    }

    proof fn coverage<L:Readers,C>(self,p:Problem,g:State,r:Subscriptions<L,C>,ids:Seq<OriginId>,k:Key)
        requires g.ready(),represents_solution(p,g),
            forall|s:OriginId| #[trigger] ids.to_set().contains(s) ==> self.watched(g,r,s),
        ensures self.read(g,ids).keys.no_duplicates(),
            self.read(g,ids).keys.contains(k) <==> (self.unknown==Some(k) ||
                exists|s:OriginId| #[trigger] ids.to_set().contains(s) && self.reports(p,g,s,k)),
        decreases ids.len(),
    {
        if ids.len()>0 {
            let prev=ids.drop_last();
            let x=ids.last();
            let cells=self.row(g,x);
            assert(prev.push(x) =~= ids);
            inserted(prev,x,ids);
            assert forall|s:OriginId| #[trigger] prev.to_set().contains(s) implies self.watched(g,r,s) by {
                assert(ids.to_set().contains(s));
            }
            self.coverage(p,g,r,prev,k);
            if exists|s:OriginId| #[trigger] prev.to_set().contains(s) && self.reports(p,g,s,k) {
                let s=choose|s:OriginId| #[trigger] prev.to_set().contains(s) && self.reports(p,g,s,k);
                assert(ids.to_set().contains(s));
            }
            let earlier=self.read(g,prev).keys;
            membership(earlier,cells);
            assert(ids.to_set().contains(x));
            let all=self.read(g,ids).keys;
            assert(all.to_set().contains(k)==all.contains(k));
            if exists|s:OriginId| #[trigger] ids.to_set().contains(s) && self.reports(p,g,s,k) {
                let s=choose|s:OriginId| #[trigger] ids.to_set().contains(s) && self.reports(p,g,s,k);
                if s!=x {assert(prev.to_set().contains(s));}
            }
        } else {
            assert(ids.to_set() =~= Set::empty());
            if let Some(key)=self.unknown {assert(seq![key][0]==key);}
            assert(self.read(g,ids).keys.contains(k)==(self.unknown==Some(k)));
        }
    }

    proof fn uncached<L:Readers,C>(self,p:Problem,g:State,r:Subscriptions<L,C>,keys:Seq<Key>)
        requires g.ready(),represents_solution(p,g),self.answers(g,r,keys),
        ensures keys.no_duplicates(),
            forall|k:Key| #[trigger] keys.contains(k) <==> (self.unknown==Some(k) ||
                exists|s:OriginId| #[trigger] self.roots.contains(s) && self.reports(p,g,s,k)),
            forall|order:Seq<OriginId>| crate::sorted::ordered(order) && order.to_set()==self.roots ==>
                keys==#[trigger] self.read(g,order).keys,
    {
        let ids=choose|ids:Seq<OriginId>| #[trigger] self.approved(g,r,ids) && keys==self.read(g,ids).keys;
        self.coverage(p,g,r,ids,(Part::Data,Property::Any));
        assert forall|k:Key| #[trigger] keys.contains(k) <==> (self.unknown==Some(k) ||
            exists|s:OriginId| #[trigger] self.roots.contains(s) && self.reports(p,g,s,k)) by {self.coverage(p,g,r,ids,k);}
        assert forall|order:Seq<OriginId>| crate::sorted::ordered(order) && order.to_set()==self.roots implies
            keys==#[trigger] self.read(g,order).keys by {crate::sorted::canonical(ids,order);}
    }
}
}

verus! {
pub(super) struct Path { roots:Set<OriginId>, depends:Set<Fact> }

impl Sources {
    spec fn selected(self,reader:InstanceId,q:Query)->Scope {
        match q.1 {
            Inventory::Own=>scope(self.sets,q.1,q.0.sources(),if q.0 is Open {Some((Part::Data,Property::Any))} else {None}),
            Inventory::Accessors=>Scope{kind:q.1,unknown:None,roots:(self.ancestors)(reader,q.0).roots},
        }
    }
    spec fn depends(self,reader:InstanceId,q:Query)->Set<Fact> {
        if q.1==Inventory::Own {Set::empty()}else{(self.ancestors)(reader,q.0).depends}
    }
    spec fn grows(self,a:Self)->bool {
        self.ancestors==a.ancestors && self.objects==a.objects && self.rows==a.rows &&
            (self.sets==a.sets || self.sets.extends(a.sets))
    }
}
pub(super) closed spec fn traversable<H:CatalogModel>(h:&H,reader:InstanceId,q:Query)->bool {
    let v=h.sources();
    let roots=v.selected(reader,q).roots;
    &&& access(h) && h.subscriptions().active()==Some(current(h.subscriptions().site(),reader))
    &&& walk::within(v.sets,q.0.sources(),27)
    &&& forall|s:OriginId| #[trigger] roots.contains(s) ==> s.0<v.objects.len()
    &&& h.graph()@.rows.len()+roots.len()<=u32::MAX as nat+1
}

spec fn archive<H:CatalogModel>(h:&H)->Memory<H>{h.subscriptions().memo()}

spec fn unchanged_answers<H:CatalogModel>(a:&H,b:&H)->bool {
    &&& archive(a).valid() ==> archive(b).valid()
    &&& archive(a).properties==archive(b).properties && archive(a).projections==archive(b).projections
    &&& forall|q:Query| #[trigger] archive(b).entry(q)==archive(a).entry(q)
}

pub(super) closed spec fn traced<H:CatalogModel>(a:&H,b:&H,r:InstanceId,base:Provenance,result:Provenance)->bool {
    let route=(a.sources().ancestors)(r,base);
    &&& unchanged_answers(a,b) && b.graph()==a.graph() && b.worklist()==a.worklist() && b.sources().grows(a.sources())
    &&& b.subscriptions().ready() && a.subscriptions().retains(b.subscriptions())
    &&& walk::within(b.sources().sets,result.sources(),27)
    &&& walk::support(b.sources().sets,result.sources())==route.roots
    &&& forall|f:Fact| #[trigger] route.depends.contains(f) ==> b.subscriptions().watches(f)
}

pub(super) closed spec fn selected<H:CatalogModel>(a:&H,b:&H,r:InstanceId,q:Query,out:(Members,Option<Key>))->bool {
    let v=a.sources();
    &&& unchanged_answers(a,b) && b.graph()==a.graph() && b.worklist()==a.worklist() && b.sources().grows(v)
    &&& can_read(b,r,out.0) && a.subscriptions().retains(b.subscriptions())
    &&& v.selected(r,q)==scope(b.sources().sets,q.1,out.0,out.1)
    &&& forall|f:Fact| #[trigger] v.depends(r,q).contains(f) ==> b.subscriptions().watches(f)
}
}

verus! {
impl Scope {
    proof fn transported<L:Readers,C>(self,a:State,r:Subscriptions<L,C>,b:State,s:Subscriptions<L,C>,keys:Seq<Key>)
        requires self.answers(a,r,keys),a.ready(),b.ready(),r.follows(s),
            forall |i:InventoryId| i.0<a.rows.len() && #[trigger] r.watches(Fact::Inventory(i)) ==>
                i.0<b.rows.len() && a.rows[i.0 as int].address==b.rows[i.0 as int].address
                    && a.rows[i.0 as int].local==b.rows[i.0 as int].local,
        ensures self.answers(b,s,keys),
    {
        let ids=choose |ids:Seq<OriginId>| #[trigger] self.approved(a,r,ids) && self.read(a,ids).keys==keys;
        assert forall|x:OriginId| #[trigger] self.roots.contains(x) implies
            self.watched(b,s,x) && self.row(a,x)==self.row(b,x) by {
            assert(self.selected(a,x)==self.selected(b,x));
        }
        assert forall|i:int|0<=i<ids.len() implies self.row(a,#[trigger] ids[i])==self.row(b,ids[i]) by {
            assert(ids.to_set().contains(ids[i]));
        }
        self.stable(a,b,ids);
        assert(self.approved(b,s,ids));
    }
}

spec fn justified<H:CatalogModel>(h:&H,r:InstanceId,q:Query,keys:Seq<Key>)->bool {
    let v=h.sources();
    &&& walk::within(v.sets,q.0.sources(),27)
    &&& forall|f:Fact| #[trigger] v.depends(r,q).contains(f) ==> h.subscriptions().watches(f)
    &&& v.selected(r,q).answers(h.graph()@,h.subscriptions(),keys)
}

spec fn accurate<H:CatalogModel>(h:&H,r:InstanceId)->bool {
    &&& archive(h).valid()
    &&& forall|q:Query| (#[trigger] archive(h).entry(q)).is_some() ==>
        justified(h,r,q,archive(h).result(q).unwrap())
}

spec fn keys_fixed<H:CatalogModel>(a:&H,b:&H)->bool {
    let g=a.graph()@;
    let h=b.graph()@;
    forall |i:InventoryId| i.0<g.rows.len() && #[trigger] a.subscriptions().watches(Fact::Inventory(i))
        ==> i.0<h.rows.len() && g.rows[i.0 as int].address==h.rows[i.0 as int].address
            && g.rows[i.0 as int].local==h.rows[i.0 as int].local
}

proof fn kept_answer<H:CatalogModel>(a:&H,b:&H,r:InstanceId,q:Query,keys:Seq<Key>)
    requires justified(a,r,q,keys),access(a),access(b),a.subscriptions().follows(b.subscriptions()),
        b.sources().sets==a.sources().sets || b.sources().sets.extends(a.sources().sets),
        a.sources().ancestors==b.sources().ancestors || a.sources().selected(r,q)==b.sources().selected(r,q)
            && a.sources().depends(r,q)==b.sources().depends(r,q),
        keys_fixed(a,b),
    ensures justified(b,r,q,keys),
{
    let v=a.sources();
    v.sets.retained(b.sources().sets,q.0.sources());
    let read=v.selected(r,q);
    assert(v.depends(r,q)==b.sources().depends(r,q));

    read.transported(a.graph()@,a.subscriptions(),b.graph()@,b.subscriptions(),keys);
}
}

verus! {
spec fn learned<H:CatalogModel>(a:&H,b:&H,r:InstanceId,q:Query,keys:Seq<Key>)->bool {
    &&& access(b) && b.sources().grows(a.sources())
    &&& a.subscriptions().retains(b.subscriptions())
    &&& a.graph()@.rows.is_prefix_of(b.graph()@.rows)
    &&& justified(b,r,q,keys)
    &&& archive(b).vacant() || unchanged_answers(a,b)
}

proof fn gathered_answer<H:CatalogModel>(a:&H,b:&H,c:&H,r:InstanceId,q:Query,inputs:(Members,Option<Key>),keys:Seq<Key>)
    requires traversable(a,r,q),selected(a,b,r,q,inputs),
        scope(b.sources().sets,q.1,inputs.0,inputs.1).gathered(b,c,keys),
    ensures learned(a,c,r,q,keys),
{
    let v=a.sources();
    v.sets.retained(c.sources().sets,q.0.sources());
    assert(v.depends(r,q)==c.sources().depends(r,q));
}

pub(super) closed spec fn cacheable<H:CatalogModel>(a:&H,r:InstanceId,q:Query)->bool {
    &&& traversable(a,r,q) && accurate(a,r)
    &&& a.subscriptions().site().is_some() && a.subscriptions().site().unwrap().0==r
}

type Span<H>=<<H as Tables>::Pool as AnswerPool>::Span;
pub(super) closed spec fn inspected<H:CatalogModel>(h:&H,r:InstanceId,q:Query,s:Span<H>)->bool {
    &&& access(h) && accurate(h,r) && archive(h).entry(q)==Some(s)
    &&& justified(h,r,q,archive(h).properties.slices()[s])
    &&& archive(h).properties.slices().contains_key(s)
}

proof fn remember_answer<H:CatalogModel>(a:&H,b:&H,z:&H,r:InstanceId,q:Query,keys:Seq<Key>,s:Span<H>)
    requires cacheable(a,r,q),learned(a,b,r,q,keys),archive(b).valid(),
        archive(b).saved(archive(z),q,keys,s),b.subscriptions().replaced(z.subscriptions()),
        b.sources()==z.sources(),b.graph()==z.graph(),b.worklist()==z.worklist(),
    ensures inspected(z,r,q,s),
{
    let x=b.subscriptions();
    let y=z.subscriptions();
    x.kept(y);
    kept_answer(b,z,r,q,keys);
    assert forall|t:Query| (#[trigger] archive(z).entry(t)).is_some() implies
        justified(z,r,t,archive(z).result(t).unwrap()) by {
        if t!=q {
            if archive(b).vacant() {archive(b).cleared(archive(a));assert(archive(b).entry(t).is_none());}
            let found=archive(a).result(t).unwrap();
            assert(keys_fixed(a,z));
            kept_answer(a,z,r,t,found);
        }
    }
}
}

verus! {
enum Change {
    Subscribe,
    Mark(Fact),
    Register(Address,InventoryId),
    Publish(OriginId,Key),
    Offer(InventoryId,Input),
    Link(Context,Members),
    Clear,
}

// An update to the prototype closure must report a dependency of the old
// path. No restriction is needed on which keys or origins it adds.
spec fn transition<H:CatalogModel>(a:&H,b:&H,r:InstanceId,event:Change)->bool {
    let (g,x,p,u)=state(a);
    let (h,y,t,v)=state(b);
    &&& event is Clear || v.sets==u.sets || v.sets.extends(u.sets)
    &&& event is Clear || u.ancestors==v.ancestors || (event matches Change::Mark(f) &&
        forall |base:Provenance| #[trigger] (u.ancestors)(r,base)!=(v.ancestors)(r,base)
            ==> (u.ancestors)(r,base).depends.contains(f))
    &&& match event {
        Change::Subscribe=>x.follows(y) && x.memo()==y.memo() && g==h,
        Change::Mark(f)=>marked(x,y,p,t,f) && g==h,
        Change::Register(addr,id)=>requested(a,b,addr,id),
        Change::Publish(src,k)=>g.published(h,x,y,p,t,src,k,2),
        Change::Offer(i,d)=>g.propagated(h,x,y,p,t,i,d),
        Change::Link(c,m)=>connected(a,b,c,m),
        Change::Clear=>y.memo().vacant(),
    }
}

proof fn update_history<H:CatalogModel>(a:&H,b:&H,r:InstanceId,event:Change)
    requires access(a),access(b),accurate(a,r),transition(a,b,r,event),
    ensures accurate(b,r),
{
    let (g,x,p,u)=state(a);
    let (h,y,t,v)=state(b);
    if y.memo().vacant() {y.memo().cleared(x.memo());return;}
    assert(keys_fixed(a,b)) by {
        assert forall|i:InventoryId| i.0<g@.rows.len() && #[trigger] x.watches(Fact::Inventory(i))
            implies i.0<h@.rows.len() && g@.rows[i.0 as int].address==h@.rows[i.0 as int].address
                && g.local(i)==h.local(i) by {
            let j=i.0 as int;
            if event is Register {assert(g@.rows.is_prefix_of(h@.rows));}
            else if g!=h {
                assert(g.problem@.represents(j,g@.rows[j]));
                assert(h.problem@.represents(j,h@.rows[j]));
                assert(h.problem@.preserves(g.problem@,j));
                if !(event is Link) {assert(!wave(g@,x,p).changes(wave(h@,y,t),i));}
            }
        }
    }
    assert forall|q:Query| (#[trigger] archive(b).entry(q)).is_some() implies
        justified(b,r,q,archive(b).result(q).unwrap()) by {
        let keys=x.memo().result(q).unwrap();
        if u.ancestors!=v.ancestors && q.1==Inventory::Accessors && (u.ancestors)(r,q.0)!=(v.ancestors)(r,q.0) {
            let f=event->Mark_0;
            assert(u.depends(r,q).contains(f));
        }
        if q.1==Inventory::Own {u.sets.retained(v.sets,q.0.sources());}
        kept_answer(a,b,r,q,keys);
    }
}
}
