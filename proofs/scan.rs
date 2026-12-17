verus! {
// Appending rows adds exactly their field capacity.
#[verifier::nonlinear]
pub proof fn rows(start:int,end:int,width:int)
    requires start<=end,0<=width,
    ensures (end-start)*width==end*width-start*width,
        start*width<=end*width, start<end ==> start*width+width<=end*width,
{}

impl<K> Position<K> {
    pub closed spec fn offset(self)->K {self.0}
}

impl<K> Scan<K> {
    pub closed spec fn log(&self)->Seq<K> {self.trace@}
    pub open spec fn probes(&self)->nat {self.log().len()}

}

impl Scan {
    pub open spec fn traversed(self,base:Self,n:nat)->bool {
        self.probes()==base.probes()+n && n<=usize::MAX as nat+1 && (self==base || self.ordered(base,n))
    }

    pub closed spec fn ordered(self,base:Self,n:nat)->bool {
        base.log().is_prefix_of(self.log()) && forall|j:int| 0<=j<n ==> #[trigger] self.log()[base.probes()+j]==j as usize
    }

    pub open spec fn issued(self,next:Self,i:usize)->bool {
        &&& next.log()==self.log().push(i)
        &&& forall|base:Self| #[trigger] self.traversed(base,i as nat) ==> next.traversed(base,i as nat+1)
    }

    proof fn issue(self,next:Self,i:usize)
        requires next.log()==self.log().push(i),
        ensures self.issued(next,i),
    {
        assert forall|base:Self| #[trigger] self.traversed(base,i as nat) implies next.traversed(base,i as nat+1) by {
            assert forall|j:int| 0<=j<i+1 implies #[trigger] next.log()[base.probes()+j]==j as usize by {
                if j<i {assert(self.log()[base.probes()+j]==j as usize);}
            }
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
