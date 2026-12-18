verus! {
impl<K> Position<K> {
    pub closed spec fn offset(self)->K {self.0}
}

impl<K> Scan<K> {
    pub closed spec fn log(&self)->Seq<K> {self.trace@}
    pub open spec fn probes(&self)->nat {self.log().len()}

}

impl Scan {
    pub closed spec fn traversed(self,base:Self,n:nat)->bool {
        &&& self.probes()==base.probes()+n
        &&& n<=usize::MAX as nat+1
        &&& base.log().is_prefix_of(self.log())
        &&& forall|j:int| 0<=j<n ==> #[trigger] self.log()[base.probes()+j]==j as usize
    }

    pub broadcast proof fn start(self)
        ensures #[trigger] self.traversed(self,0nat),
    {}

    pub broadcast proof fn step(self,base:Self,i:usize,next:Self)
        requires self.traversed(base,i as nat), next.log()==self.log().push(i),
        ensures #[trigger] self.traversed(base,i as nat) ==> #[trigger] next.log()==self.log().push(i) ==> next.traversed(base,i as nat+1),
    {
        assert forall|j:int| 0<=j<i+1 implies #[trigger] next.log()[base.probes()+j]==j as usize by {
            if j<i {assert(self.log()[base.probes()+j]==j as usize);}
        }
    }

    pub proof fn exact(self,base:Self,n:nat,terminal:bool)
        requires self.traversed(base,n+terminal as nat),
        ensures self.probes()-base.probes()==n+terminal as nat,
            self.log().skip(base.probes() as int).no_duplicates(),
            forall|j:int| 0<=j<n ==> #[trigger] self.log()[base.probes()+j]==j as usize,
            terminal ==> self.log().last()==n as usize,
    {
        if terminal {assert(self.log()[base.probes()+n as int]==n as usize);}
        let v=self.log().skip(base.probes() as int);
        assert forall|i:int,j:int| 0<=i<j<v.len() implies #[trigger] v[i]!=#[trigger] v[j] by {
            assert(v[i]==self.log()[base.probes()+i] && v[j]==self.log()[base.probes()+j]);
        }
    }
}
}
