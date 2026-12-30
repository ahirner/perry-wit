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
        forall |x:usize,y:Option<usize>| !(#[trigger] out.rule(x,y))))]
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
            forall |x:usize,y:Option<usize>| #[trigger] final(self).rule(x,y) <==> old(self).rule(x,y) || x==i && y is None && !permitted))]
    pub(super) fn constrain(&mut self, i: usize, permitted: bool) {
        if !permitted && self.allowed[i] {
            proof_decl! { assert(!self.work@.contains(i)); }
            self.allowed[i] = false;
            self.work.push(i);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(),i<old(self).size(),j<old(self).size(),
        ensures final(self).valid(),final(self).size()==old(self).size(),final(self).links()==old(self).links()+1,
            forall |x:usize,y:Option<usize>| #[trigger] final(self).rule(x,y) <==> old(self).rule(x,y) || x==i && y==Some(j)))]
    pub(super) fn require(&mut self, i: usize, j: usize) {
        self.users[j].push(i);
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),
        ensures out@.len()==self.size(),solves(out@,self.rules())))]
    pub(super) fn greatest(mut self) -> Vec<bool> {
        proof_decl! {
            let ghost start=self;
            assert forall |x:usize| #[trigger] self.work@.contains(x) implies reachable(start.rules(),x)
                by {follow(start.rules(),None,x);}
        }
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
                    proof_decl! {
                        assert(!self.work@.contains(parent));
                        assert(readers@.contains(parent));
                        follow(start.rules(),Some(at),parent);
                    }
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
            let ghost domain=Set::range(0usize,start.size() as usize);
            self.work@.unique_seq_to_set();
            assert(self.work@.to_set()<=domain);
            vstd::set_lib::lemma_len_subset(self.work@.to_set(),domain);
            assert(cursor<=start.size());
            let ghost keep=|x:usize| x>=start.size() || self.allowed@[x as int];
            assert(stable(start.rules(),keep));
            assert forall |x:usize| keep(x)==#[trigger] survives(start.rules(),x) &&
                survives(start.rules(),x)==!reachable(start.rules(),x) by {
                assert(self.work@.contains(x)==!keep(x));
                obstruction(start.rules(),x);
            }
        }
        self.allowed
    }
}
