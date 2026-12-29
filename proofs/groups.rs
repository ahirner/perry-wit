verus! {
use Position::*;
impl Layouts {
    pub(super) closed spec fn head(self,k:usize)->bool {k<self.size() && self.parent@[k as int]==k}
    pub closed spec fn size(self)->nat { self.parent@.len() }
    pub(super) closed spec fn allocated(self,z:Self,i:usize)->bool {
        z.valid() && i==self.size() && z.parent@==self.parent@.push(i) && z.environments==self.environments
    }
    pub closed spec fn valid(self)->bool {
        &&& self.parent@.len()<=usize::MAX
        &&& vstd::std_specs::hash::hash_map_inv(&self.environments)
        &&& forall |h:TypeHandle| self.environments@.contains_key(h) ==> #[trigger] self.environments@[h]<self.parent@.len()
        &&& forall |i:int| 0<=i<self.parent@.len() ==> #[trigger] self.parent@[i]<=i
    }
    pub(super) closed spec fn label(self,i:usize)->usize decreases i {
        if i<self.parent@.len() && self.parent@[i as int]<i { self.label(self.parent@[i as int]) } else {i}
    }
    pub(super) closed spec fn knows(self,x:Position)->bool { x matches Cell(i) ==> i<self.parent@.len() }
    pub(super) closed spec fn class(self,x:Position)->Position {
        match x {
            Cell(i)=>Cell(self.label(i)),
            Environment(t)=>match self.environments@.get(t) {Some(k)=>Cell(self.label(k)),_=>x}
        }
    }
    pub(super) closed spec fn same(self,y:Self)->bool {
        &&& self.environments==y.environments && self.parent@.len()==y.parent@.len()
        &&& forall |i:usize| i<self.parent@.len() ==> self.label(i)==#[trigger] y.label(i)
    }
    pub(super) closed spec fn joined(self,z:Self,i:usize,p:Position,out:Option<(usize,usize)>)->bool {
        let a=self.class(Cell(i));
        let b=self.class(p);
        let c=z.class(Cell(i));
        &&& z.valid() && z.parent@.len()==self.parent@.len() && (c==a || c==b)
        &&& forall |x:Position| self.knows(x) ==> #[trigger] z.class(x)==
            if self.class(x)==a || self.class(x)==b {c} else {self.class(x)}
        &&& match out {
            Some((head,gone))=>c==Cell(head) && head<gone<self.parent@.len() &&
                ((a==c && b==Cell(gone)) || (b==c && a==Cell(gone))),
            None=>a==b || b is Environment,
        }
    }
    proof fn rewrite(self,z:Self,f:spec_fn(usize)->usize)
        requires z.valid(),self.parent@.len()==z.parent@.len(),
            forall |i:usize| i<z.parent@.len() ==> {
                let j=#[trigger] z.parent@[i as int];
                f(self.label(i))==if j==i {i} else {f(self.label(j))}
            }
        ensures forall |i:usize| i<z.parent@.len() ==> #[trigger] z.label(i)==f(self.label(i))
    {
        let ok=Seq::new(z.size(),|i:int| z.label(i as usize)==f(self.label(i as usize)));
        ok.index_of_first_ensures(false);
        if let Some(k)=ok.index_of_first(false) {
            let j=z.parent@[k];
            if j<k {assert(ok[j as int]);}
            assert(ok[k]);
        }
        assert forall |i:usize| i<z.parent@.len() implies #[trigger] z.label(i)==f(self.label(i)) by {
            if !ok[i as int] {assert(ok.contains(false));}
        }
    }
}
}
