use crate::engine::postings::Offsets;
/// A choice survives when neither it nor anything it requires is ruled out.
pub(super) struct Dependencies {
    users: Vec<Offsets>,
    allowed: Vec<bool>,
    work: Vec<usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Dependencies {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.valid(),out.size()==n,out.links()==0,
        forall |m:Seq<bool>| #[trigger] out.admits(m) <==> m.len()==n))]
    pub(super) fn new(n: usize) -> Self {
        let mut users = Vec::with_capacity(n);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant users@.len()==_i,total(users@,|v:Offsets|v@.len())==0,
            forall |k:int| 0<=k<_i ==> (#[trigger] users@[k])@.len()==0))]
        for _i in 0..n {
            proof_decl! { let ghost prev=users@; }
            users.push(Offsets::empty());
            proof_decl! {assert(users@.drop_last() =~= prev);}
        }
        Self {
            users,
            allowed: vec![true; n],
            work: Vec::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(),i<old(self).size(),
        ensures final(self).valid(),final(self).size()==old(self).size(),final(self).links()==old(self).links(),
            forall |m:Seq<bool>| #[trigger] final(self).admits(m) <==> old(self).admits(m) && (!m[i as int] || permitted)))]
    pub(super) fn constrain(&mut self, i: usize, permitted: bool) {
        if !permitted && self.allowed[i] {
            proof_decl! { assert(!self.work@.contains(i)); }
            self.allowed[i] = false;
            self.work.push(i);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(),i<old(self).size(),j<old(self).size(),
        ensures final(self).valid(),final(self).size()==old(self).size(),final(self).links()==old(self).links()+1,
            forall |m:Seq<bool>| #[trigger] final(self).admits(m) <==> old(self).admits(m) && (m[i as int] ==> m[j as int])))]
    pub(super) fn require(&mut self, i: usize, j: usize) {
        self.users[j].push(i);
        proof_decl! { assert(self.users@[j as int]@.contains(i));
        assert forall |m:Seq<bool>| #[trigger] self.admits(m) implies old(self).admits(m) by {
            assert forall |x:int,y:usize| 0<=x<self.size() && !m[x] && #[trigger] old(self).users@[x]@.contains(y) implies !m[y as int] by {
                assert(self.users@[x]@.contains(y));
            }
        } }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),
        ensures complement(out.0@,out.1@),out.1@.len()<=self.size(),self.admits(out.0@),
            forall |m:Seq<bool>| #[trigger] self.admits(m) ==> subset(m,out.0@)))]
    pub(super) fn greatest(mut self) -> (Vec<bool>, Vec<usize>) {
        proof_decl! { let ghost start=self; }
        let mut cursor = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            start.progress(self,cursor as int),cursor<=self.work.len(),
            decreases usize::MAX-cursor
        ))]
        while cursor < self.work.len() {
            let at = self.work[cursor];
            proof_decl! { assert(self.work@.contains(at)); }
            let readers = self.users[at].as_slice();
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                start.progress(self,cursor as int),cursor<self.work.len(),self.work@[cursor as int]==at,
                forall |k:int| 0<=k<i ==> !self.allowed@[#[trigger] readers@[k] as int]
            ))]
            for i in 0..readers.len() {
                let parent = readers[i];
                if self.allowed[parent] {
                    proof_decl! { assert(!self.work@.contains(parent));assert(readers@.contains(parent)); }
                    self.allowed[parent] = false;
                    proof_decl! {let ghost prev=self.work@;}
                    self.work.push(parent);
                    proof_decl! { assert(self.work@.take(cursor as int) =~= prev.take(cursor as int)); }
                }
            }
            proof_decl! { assert(self.work@.take(cursor+1) =~= self.work@.take(cursor as int).push(at)); }
            cursor += 1;
        }
        proof_decl! {
            broadcast use Seq::<_>::to_set_ensures;
            let ghost domain=Seq::new(self.size(),|i:int| i as usize);
            self.work@.unique_seq_to_set();
            domain.lemma_cardinality_of_set();
            assert(self.work@.to_set()<=domain.to_set()) by {
                assert forall |i:usize| #[trigger] self.work@.to_set().contains(i) implies domain.to_set().contains(i)
                    by { let j=self.work@.index_of(i); assert(domain[i as int]==i); }
            }
            vstd::set_lib::lemma_len_subset(self.work@.to_set(),domain.to_set());
        }
        (self.allowed, self.work)
    }
}
