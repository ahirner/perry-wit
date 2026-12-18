use crate::coverage::{add,accumulate,accumulated,concatenate};
verus! {
pub(super) trait KeyView:Sized { spec fn entries(&self)->Seq<Key>; }

pub(super) open spec fn cross(key:Key)->Key {
    (key.0,crate::property::unknown(key.1))
}

// Consumers can keep their own precise keys, subscribe late and extend
// their input again. Keep the order of the first observation of each key.
spec fn receive(local:Seq<Key>,keys:Seq<Key>)->Seq<Key> {
    accumulate(local,keys,|k:Key|Some(cross(k)))
}

pub(super) closed spec fn summary(keys:Seq<Key>) -> Seq<Key> { receive(seq![],keys) }

spec fn exports(raw:Set<Key>,key:Key)->bool {
    exists |k:Key| #[trigger] raw.contains(k) && cross(k)==key
}
spec fn image(raw:Set<Key>,visible:Set<Key>) -> bool {
    forall |key:Key| #[trigger] visible.contains(key) <==> exports(raw,key)
}

proof fn received(local:Seq<Key>,s:Seq<Key>,key:Key)
    ensures receive(local,s).contains(key) <==>
        local.contains(key) || exists |k:Key| #[trigger] s.to_set().contains(k) && cross(k)==key,
{
    accumulated(local,s,|k:Key|Some(cross(k)));
    assert(receive(local,s).to_set().contains(key)==receive(local,s).contains(key));
}

proof fn exact_image(s:Seq<Key>)
    ensures image(s.to_set(),summary(s).to_set()), summary(s).no_duplicates(), summary(s).len()<=s.len(),
{
    accumulated(seq![],s,|k:Key|Some(cross(k)));
}

proof fn factor(local:Seq<Key>,raw:Seq<Key>)
    ensures receive(local,raw)==receive(local,summary(raw)),
    decreases raw.len(),
{
    if raw.len()>0 {
        let p=raw.drop_last();
        let k=cross(raw.last());
        let q=summary(p);
        factor(local,p);
        if q.contains(k) {
            received(seq![],p,k);
            received(local,p,k);
        } else {
            assert(summary(raw).drop_last()==q && summary(raw).last()==k);
        }
    }
}

// Any prefix and future suffix, including a late consumer whose prefix is empty.
proof fn incremental(local:Seq<Key>,before:Seq<Key>,delta:Seq<Key>,future:Seq<Key>)
    ensures
        summary(before+delta)==receive(summary(before),summary(delta)),
        receive(local,before+delta+future)==receive(receive(local,summary(before+delta)),future),
        summary(before+delta)==summary(before) ==>
            receive(local,before+delta+future)==receive(local,before+future),
{
    concatenate(seq![],before,delta,|k:Key| Some(cross(k)));
    factor(summary(before),delta);
    concatenate(local,before+delta,future,|k:Key| Some(cross(k)));
    factor(local,before+delta);
    factor(local,before);
    concatenate(local,before,future,|k:Key| Some(cross(k)));
}

proof fn extend_summary(keys:Seq<Key>,key:Key)
    ensures
        add(keys,key).to_set()==keys.to_set().insert(key),
        summary(add(keys,key))==add(summary(keys),cross(key)),
        summary(add(keys,key)).no_duplicates(),
        summary(add(keys,key)).len()<=add(keys,key).len(),
        image(add(keys,key).to_set(),summary(add(keys,key)).to_set()),
        keys.contains(key) ==> summary(keys).contains(cross(key)),
        keys.contains(key) && summary(keys)==keys ==> cross(key)==key,
{
    if keys.contains(key) {
        received(seq![],keys,cross(key));
        received(seq![],keys,key);
        assert(keys.to_set().contains(key));
    } else {
        assert(keys.push(key).drop_last()==keys);
    }
    inserted(keys,key,add(keys,key));
    exact_image(add(keys,key));
}

spec fn summarized(local:Seq<Key>,visible:Seq<Key>,overhead:nat)->bool {
    &&& local.no_duplicates() && local.len()<=usize::MAX
    &&& visible==summary(local) && visible.no_duplicates()
    &&& visible.len()<=local.len() && image(local.to_set(),visible.to_set())
    &&& overhead<=local.len()
}

impl<S:Keys> Descriptors<S> {
    pub(super) closed spec fn visible(self)->Seq<Key> {
        match self.image {Some(m)=>m.entries(),None=>self.local.entries()}
    }

    // One bulk copy charges the existing prefix. Each later local insertion
    // charges exactly one image offer, even when the image stays unchanged.
    spec fn overhead(self)->nat {if self.image.is_some() {self.local.entries().len()} else {0}}

    spec fn occupied(self)->nat {
        let Descriptors{local,image,attempts,copies,projected}=self;
        local.entries().len()+match image {Some(a)=>a.entries().len(), None=>0nat}
    }

    pub(super) closed spec fn valid(self)->bool {
        &&& summarized(self.local.entries(),self.visible(),self.overhead())
        &&& self.attempts.probes()>=self.local.entries().len()
        &&& self.copies.probes()==self.image.is_some() as nat
    }

    pub(super) closed spec fn empty(self)->bool {
        self.valid() && self.local.entries()==seq![] && self.attempts.probes()==0
    }

    pub(super) closed spec fn accepted(self,z:Self,k:Key,r:Growth)->bool {
        &&& z.valid()
        &&& z.local.entries()==add(self.local.entries(),k)
        &&& z.local.entries().to_set()==self.local.entries().to_set().insert(k)
        &&& z.visible()==add(self.visible(),cross(k))
        &&& z.attempts.probes()==self.attempts.probes()+1
        &&& z.copies.probes()>=self.copies.probes()
        &&& z.projected.probes()>=self.projected.probes()
        &&& z.overhead()==self.overhead()+z.projected.probes()-self.projected.probes()+
            if z.copies.probes()>self.copies.probes() {self.local.entries().len()}else{0nat}
        &&& r==if self.local.entries().contains(k){Growth::Duplicate}
            else if self.visible().contains(cross(k)){Growth::Local}
            else{Growth::Forward(Input::Descriptor(cross(k)))}
    }
}
}

use crate::property::{matches_slot,NameModel};

verus! {
pub(super) open spec fn observes<T:NameModel>(t:&T,q:Selector,s:Seq<Key>)->bool {
    exists |k:Key| #[trigger] s.to_set().contains(k) && matches_slot(t,q,Selector::Member(k.0,k.1))
}

impl Parts {
    pub(crate) closed spec fn contains(self, p:Part) -> bool {
        self.0@[match p {Part::Data=>0int,Part::Getter=>1int,Part::Setter=>2int}]
    }
    pub(crate) closed spec fn reflects(self,p:Part)->bool {
        exists|q:Part| #[trigger] self.contains(q) && (p==Part::Data)==(q==Part::Data)
    }
}

pub(super) closed spec fn describes<T:NameModel>(t:&T,key:Property,s:Seq<Key>,out:Parts)->bool {
    forall|p:Part| #[trigger] out.contains(p)==observes(t,Selector::Own(p,key),s)
}
proof fn extended<T:NameModel>(t:&T,key:Property,s:Seq<Key>,out:Parts)
    requires s.len()>0,forall|p:Part| #[trigger] out.contains(p)==
        (observes(t,Selector::Own(p,key),s.drop_last()) || matches_slot(t,Selector::Own(p,key),Selector::Member(s.last().0,s.last().1))),
    ensures describes(t,key,s,out),
{
    assert forall|p:Part| #[trigger] out.contains(p)==observes(t,Selector::Own(p,key),s) by {
        crate::coverage::last_witness(s,|k:Key|matches_slot(t,Selector::Own(p,key),Selector::Member(k.0,k.1)));
    }
}

proof fn factor_lookup<T:NameModel>(t:&T,q:Selector,s:Seq<Key>)
    ensures observes(t,q,s)==observes(t,q,summary(s)),
{
    exact_image(s);
    if observes(t,q,s) {
        let k=choose|k:Key| #[trigger] s.to_set().contains(k) && matches_slot(t,q,Selector::Member(k.0,k.1));
        assert(summary(s).to_set().contains(cross(k)));
    }
    if observes(t,q,summary(s)) {
        let y=choose|y:Key| #[trigger] summary(s).to_set().contains(y) && matches_slot(t,q,Selector::Member(y.0,y.1));
        let k=choose|k:Key| #[trigger] s.to_set().contains(k) && cross(k)==y;
    }
}
}
