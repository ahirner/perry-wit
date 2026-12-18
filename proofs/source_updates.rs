verus! {
type Origins=Set<OriginId>;

spec fn indexed<H:CatalogModel>(a:&H,c:Context)->Origins {
    let links=a.graph().connected@;
    if links.contains_key(c){walk::support(a.sources().sets,links[c])}else{Set::empty()}
}

// Each step uses the membership changes of the two supplied sets. Repeated
// submissions still visit a root. Only new members request an inventory.
struct SourceUpdates {
    last:Origins, offers:nat, added:nat, removed:nat, requests:nat, traversal:Traversal,
}

impl SourceUpdates {
    spec fn receive(self,input:Origins,seen:Traversal,calls:nat)->Self {
        Self{last:input,offers:self.offers+1,added:self.added+input.difference(self.last).len(),
            removed:self.removed+self.last.difference(input).len(),requests:self.requests+calls,
            traversal:self.traversal.plus(seen)}
    }

    spec fn valid(self,seen:Origins)->bool{
        &&& self.last==seen && self.requests==self.added && self.added==self.last.len()+self.removed
        &&& self.traversal.within(self.offers,walk::RADIX_HEIGHT,self.added,self.removed)
    }
}

proof fn first_update()
    ensures (SourceUpdates{last:Set::empty(),removed:0,added:0,offers:0,
        traversal:Traversal{checks:0,regions:0,current:0,prior:0},requests:0}).valid(Set::empty()),
{}

proof fn source_update<H:CatalogModel>(h:SourceUpdates,a:&H,b:&H,c:Context,m:Members,v:Visits)
    requires costed(),connectable(a,c,m),connected(a,b,c,m),v.bounded(a.sources().sets,change(a,c,m),walk::RADIX_HEIGHT),
        h.valid(indexed(a,c)),
    ensures h.receive(walk::support(a.sources().sets,m),v.counts(),(b.graph()@.total().inspections-a.graph()@.total().inspections) as nat).valid(indexed(b,c)),
        forall|x:Context| x!=c ==> #[trigger] indexed(a,x)==indexed(b,x),
{
    let d=change(a,c,m);
    let u=a.sources().sets;
    let input=d.inputs(u);
    assert(input.intersect(h.last) =~= h.last.intersect(input));
    vstd::set_lib::lemma_set_difference_len(h.last,input);
    vstd::set_lib::lemma_set_difference_len(input,h.last);
    h.traversal.combine(v.counts(),h.offers,h.added,h.removed,d.required(u).len(),d.removed(u).len(),walk::RADIX_HEIGHT);
}
}
