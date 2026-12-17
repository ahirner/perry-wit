verus! {
type Origins=Set<OriginId>;

spec fn change_count(x:Origins,y:Origins)->nat{
    x.difference(y).len()+y.difference(x).len()
}

spec fn indexed<H:CatalogModel>(a:&H,c:Context)->Origins {
    let links=a.graph().connected@;
    if links.contains_key(c){walk::support(a.sources().sets,links[c])}else{Set::empty()}
}

// Per edge and destination. The input counts depend only on the supplied sets,
// including a singleton offered repeatedly before another origin arrives.
struct SourceUpdates {
    last:Origins,
    offers:nat,
    variation:nat,
    growing:bool,
    groups:nat,
    loads:nat,
    requests:nat,
}

impl SourceUpdates {
    spec fn receive(self,input:Origins,visits:Visits)->Self {
        Self{last:input,offers:self.offers+1,variation:self.variation+change_count(self.last,input),
            growing:self.growing && self.last.subset_of(input),
            groups:self.groups+visits.cost@.groups,loads:self.loads+visits.cost@.reads,
            requests:self.requests+visits.cost@.calls}
    }

    spec fn valid(self,seen:Origins)->bool{
        &&& self.last==seen
        &&& self.growing ==> self.variation==self.last.len() && self.requests==self.last.len()
        &&& self.groups<=self.offers+54*self.variation
        &&& self.loads<=(4*LEAF_WORDS+5)*self.variation
        &&& self.requests<=self.variation
    }
}

proof fn first_update()
    ensures (SourceUpdates{last:Set::empty(),growing:true,variation:0,offers:0,
        groups:0,loads:0,requests:0}).valid(Set::empty()),
{}

proof fn source_update<H:CatalogModel>(h:SourceUpdates,a:&H,b:&H,c:Context,m:Members,v:Visits)
    requires connectable(a,c,m),connected(a,b,c,m),v.bounded(a.sources().sets,change(a,c,m),27),
        h.valid(indexed(a,c)),
    ensures h.receive(walk::support(a.sources().sets,m),v).valid(indexed(b,c)),
        forall|x:Context| x!=c ==> #[trigger] indexed(a,x)==indexed(b,x),
{
    let d=change(a,c,m);
    let u=a.sources().sets;
    let input=d.inputs(u);
    let n=h.receive(input,v);
    if n.growing {
        assert(h.last.intersect(input) =~= h.last);
        assert(input.intersect(h.last) =~= h.last);
        vstd::set_lib::lemma_set_difference_len(h.last,input);
        vstd::set_lib::lemma_set_difference_len(input,h.last);
    }
    assert(v.cost@.groups<=1+54*d.changes(u));
    assert(v.cost@.reads<=69*d.changes(u));
    assert(input==walk::support(u,m));
}

proof fn linear_sources(h:SourceUpdates,seen:Origins)
    requires h.valid(seen),
    ensures ({
        let n=if h.growing{h.last.len()}else{h.variation};
        &&& h.groups<=h.offers+54*n
        &&& h.loads<=69*n
        &&& h.requests<=n
        &&& h.offers+3*h.groups+56*h.loads+h.requests<=4*h.offers+4027*n
    }),
{
    assert(h.loads<=69*h.variation);
}
}
