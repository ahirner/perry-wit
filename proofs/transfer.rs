use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::fact::{Fact,Facts,closed,facts};
broadcast use {crate::index::distinct,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
impl Transfer {
    pub(super) open spec fn history(self)->History { self.index@ }
    pub(super) open spec fn facts(self)->Facts { facts(self.history()) }
    pub(super) open spec fn watchers(self)->ISet<(Node,Reader)> {
        let m=self.readers@;
        ISet::new(|x:(Node,Reader)|m.contains_key(x.0.bucket()) && m[x.0.bucket()]@.contains(x.1))
    }
    pub(super) open spec fn steady(self,z:Self,t:&TypeTable)->bool {
        self.ready==z.ready && self.history()==z.history() && self.watchers()<=z.watchers() && z.valid(t)
    }
    pub(super) open spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t) && hash_map_inv(&self.readers)
        &&& forall |k:Bucket| self.readers@.contains_key(k) ==> (#[trigger] self.readers@[k])@.no_duplicates()
    }
    pub closed spec fn initial(self)->bool {
        self.history()==Seq::empty() && (forall |t:&TypeTable| #[trigger] self.start(t))
            && self.ready@ =~= ISet::empty() && self.watchers() =~= ISet::empty()
    }
    pub(super) open spec fn heard(self,h:History,r:Reader)->bool {
        exists |i:int| self.history().len()<=i<h.len() && (#[trigger] crate::index::owner(h[i]) matches Some(n)
            && self.watchers().contains((n,r)))
    }
    pub(super) open spec fn notified(self,z:Self,h:History)->bool {
        &&& self.readers==z.readers && self.history().is_prefix_of(h)
        &&& self.history()==h ==> self.ready==z.ready
        &&& forall |r:Reader| #[trigger] z.ready@.contains(r) == (self.ready@.contains(r) ||
            self.heard(h,r))
    }
    pub(super) open spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) open spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        &&& z.start(t) && self.notified(z,z.history()) && self.index.frontier(t,q@,z.index,z.history().len() as int)
        &&& crate::fact::least(t,self.facts().union(crate::fact::facts(q@)),z.facts())
    }

}
}
