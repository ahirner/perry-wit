use crate::coverage::inserted;
verus! {
#[cfg(ignore_space)]
pub open spec fn space() -> bool { false }
#[cfg(not(ignore_space))]
pub open spec fn space() -> bool { true }

// Last scheduling positions define the order. Repeated offers while pending
// never change a position. Reactivation after cancellation appends.
pub open spec fn due<T>(p:Seq<T>,s:Set<T>)->Seq<T>
    decreases p.len(),
{
    if p.len()==0 {seq![]} else {
        let r=p.last();
        let before=due(p.drop_last(),s.remove(r));
        if s.contains(r) {before.push(r)} else {before}
    }
}

pub open spec fn except<T>(p:Seq<T>,r:T)->Seq<T> {
    p.filter(|x:T| x!=r)
}

proof fn last<T>(p:Seq<T>,s:Set<T>,r:T)
    ensures due(p.push(r),s)==if s.contains(r) {due(p,s.remove(r)).push(r)} else {due(p,s)},
{
    assert(p.push(r).drop_last() =~= p);
    if !s.contains(r) {assert(s.remove(r) =~= s);}
}

proof fn restrict<T>(p:Seq<T>,s:Set<T>,r:T)
    ensures
        due(p,s.remove(r))==except(due(p,s),r),
        due(p,s).to_set()==s.intersect(p.to_set()),
        due(p,s).no_duplicates(),
        due(p,s.remove(r)).len()+if due(p,s).contains(r){1nat}else{0nat}==due(p,s).len(),
    decreases p.len(),
{
    if p.len()>0 {
        let a=p.drop_last();
        let x=p.last();
        let b=s.remove(x);
        let earlier=due(a,b);
        restrict(a,b,r);
        assert(a.push(x) =~= p);
        inserted(a,x,p);
        assert(!earlier.to_set().contains(x));
        assert(b.remove(r) =~= s.remove(r).remove(x));
        if s.contains(x) {
            let t=due(p,s);
            inserted(earlier,x,t);
            earlier.lemma_filter_push(x,|v:T|v!=r);
        }
        assert(due(p,s).contains(r)==due(p,s).to_set().contains(r));
        assert(due(p,s.remove(r)).len()==due(a,b.remove(r)).len()+if s.contains(x) && r!=x{1nat}else{0nat});
    }
}

proof fn cleared<T>(p:Seq<T>,s:Set<T>,r:T)
    requires s==due(p,s).to_set(),
    ensures
        due(p,s.remove(r))==except(due(p,s),r),
        due(p,s.remove(r)).to_set()==s.remove(r),
        due(p,s.remove(r)).len()+if s.contains(r){1nat}else{0nat}==due(p,s).len(),
        s.contains(r) ==> due(p,s).len()>0,
        !s.contains(r) ==> due(p,s)==except(due(p,s),r),
{
    restrict(p,s,r);
    restrict(p,s.remove(r),r);
    if !s.contains(r){assert(s.remove(r) =~= s);}
}

proof fn compact_order<T>(p:Seq<T>)
    requires p.no_duplicates(),
    ensures due(p,p.to_set())==p,
    decreases p.len(),
{
    if p.len()>0 {
        let q=p.drop_last();
        let r=p.last();
        assert(q.push(r) =~= p);
        assert(!q.contains(r)) by {
            if q.contains(r) {let i=q.index_of(r);assert(p[i]==p[p.len()-1]);}
        }
        compact_order(q);
        inserted(q,r,p);
        assert(p.to_set().remove(r) =~= q.to_set());
    }
}

proof fn suffix<T>(p:Seq<T>,i:int,r:T)
    requires 0<=i<p.len(),r==p[i],
    ensures p.skip(i).to_set()==p.skip(i+1).to_set().insert(r),
{
    let rest=p.skip(i+1);
    assert(p.skip(i) =~= seq![r]+rest);
    vstd::seq_lib::seq_to_set_distributes_over_add(seq![r],rest);
    inserted(seq![],r,seq![r]);
}

pub trait Address<I>:Sized { spec fn address(self)->I; }
pub trait MarkModel<T>:Sized { spec fn active(&self)->Set<T>; }

pub open spec fn updated<T:Key,B:MarkModel<T>>(b:B,a:B,index:T::Index,on:bool,changed:bool)->bool {
    forall |r:T| #[trigger] a.active().contains(r)==(if r.address()==index {on}else{b.active().contains(r)})
        && (r.address()==index ==> changed==(b.active().contains(r)!=on))
}

proof fn assigned<T:Key,B:MarkModel<T>>(b:B,a:B,r:T,on:bool,changed:bool)
    requires updated(b,a,r.address(),on,changed),
        forall|x:T| #[trigger] x.address()==r.address() ==> x==r,
    ensures a.active()==if on {b.active().insert(r)} else {b.active().remove(r)},
        changed==(b.active().contains(r)!=on),
{
    assert(a.active().contains(r)==on);
    if on {assert(a.active() =~= b.active().insert(r));}
    else {assert(a.active() =~= b.active().remove(r));}
}

impl<T:Key,B:Marks<T>,const W:bool> Worklist<T,B,W> {
    pub closed spec fn live(self)->Seq<T> { due(self.order@,self.scheduled.active()) }
    spec fn well(self)->bool {
        &&& usize::BITS==64 && self.live().to_set()==self.scheduled.active()
        &&& self.canceled+self.live().len()==self.order@.len()
        &&& W || (self.order@==self.live() && self.order@.no_duplicates())
    }
    pub closed spec fn ready(self)->bool {
        self.well() && (self.live().len()==0 ==> self.order@.len()==0) &&
            (space() ==> self.stale()<=self.live().len())
    }
    pub closed spec fn notices(self)->Seq<T> {self.submissions.log()}
    pub closed spec fn stale(self)->nat {self.canceled as nat}
    pub closed spec fn resident(self)->nat {self.order@.len()}
    pub closed spec fn probes(self)->(nat,nat,nat,nat) {
        (self.marks.probes(),self.pushes.probes(),self.pops.probes(),self.restores.probes())
    }

    pub open spec fn changes(self,z:Self)->(int,int,int,int) {
        let (a,b,c,d)=self.probes();
        let (x,y,w,v)=z.probes();
        (x-a,y-b,w-c,v-d)
    }

    pub open spec fn moves(self,z:Self,marks:int,pushes:int,pops:int,restores:int)->bool {
        self.notices()==z.notices() && self.changes(z)==(marks,pushes,pops,restores)
    }

    pub open spec fn submitted(self,z:Self,n:int)->bool {
        let fresh=z.resident()-self.resident();
        z.ready() && z.stale()==self.stale() && 0<=fresh<=n && self.changes(z)==(n,fresh,0,0)
    }

    pub open spec fn offers(self,z:Self,items:Seq<T>)->bool {
        self.submitted(z,items.len() as int) &&
            z.notices()==self.notices()+items && z.live()==crate::coverage::ordered_union(self.live(),items)
    }

    pub open spec fn empty(self)->bool {
        self.ready() && self.stale()==0 && self.live()==seq![] && self.notices()==seq![] && self.probes()==(0,0,0,0)
    }

    pub open spec fn enqueued(self,z:Self,w:T)->bool {
        &&& self.submitted(z,1) && z.notices()==self.notices().push(w)
        &&& z.live()==crate::coverage::add(self.live(),w)
        &&& z.live().to_set()==self.live().to_set().insert(w)
        &&& z.resident()==self.resident()+(!self.live().contains(w)) as nat
    }

    proof fn inserted(self,z:Self,w:T,fresh:bool)
        requires self.ready(),z.scheduled.active()==self.scheduled.active().insert(w),fresh==!self.scheduled.active().contains(w),
            z.order@==if fresh{self.order@.push(w)}else{self.order@},
            self.canceled==z.canceled,z.notices()==self.notices().push(w), self.changes(z)==(1,fresh as int,0,0),
        ensures self.enqueued(z,w),
    {
        if fresh {
            last(self.order@,z.scheduled.active(),w);
            assert(z.scheduled.active().remove(w) =~= self.scheduled.active());
            inserted(self.live(),w,z.live());
        }else{assert(z.scheduled.active() =~= self.scheduled.active());}
    }
}

proof fn vacant<T>(s:Set<T>)
    requires s.is_empty(),
    ensures due(seq![],s)==seq![],Seq::<T>::empty().to_set()==s,
{assert(Seq::<T>::empty().to_set() =~= s);}

proof fn popped<T>(a:Seq<T>,b:Seq<T>,work:T)
    requires a.no_duplicates(),a.len()>0,a[0]==work,b==a.skip(1),
    ensures b.no_duplicates(),b.to_set()==a.to_set().remove(work),
{
    suffix(a,0,work);
    assert(a.skip(0) =~= a);
    a.unique_seq_to_set();
    b.lemma_cardinality_of_set();
    b.lemma_no_dup_set_cardinality();
}

impl<T:Key,B:Marks<T>> Worklist<T,B,false>{
    pub(crate) open spec fn popped(self,z:Self,out:Option<T>)->bool {
        &&& z.ready() && out.is_none()==(self.live().len()==0)
        &&& if let Some(w)=out {
            &&& self.live()[0]==w && z.live()==self.live().skip(1)
            &&& z.live().to_set()==self.live().to_set().remove(w)
        }else{z.live()==self.live()}
        &&& self.moves(z,out.is_some() as int,0,1,0)
    }

    proof fn removed(self,z:Self,w:T)
        requires self.ready(),self.order@.len()>0,self.order@[0]==w,z.order@==self.order@.skip(1),
            z.scheduled.active()==self.scheduled.active().remove(w),self.moves(z,1,0,1,0),z.canceled==0,
        ensures self.popped(z,Some(w)),
    {
        popped(self.order@,z.order@,w);
        compact_order(z.order@);
    }
}

impl<T:Key,B:Marks<T>> Worklist<T,B,true>{
    // Every fresh activation is pending, canceled, or handed to a wave.
    // A compaction may restore only entries covered by removed cancellations.
    spec fn balance(self,calls:nat,canceled:nat,emitted:nat)->bool {
        let fresh=self.live().len()+canceled+emitted;
        let (marks,pushes,pops,restores)=self.probes();
        &&& canceled<=calls && fresh<=self.notices().len()
        &&& restores+self.stale()<=canceled
        &&& pops+self.resident()==fresh+restores
        &&& pushes==fresh+restores+emitted
        &&& marks==self.notices().len()+calls+pops+restores
    }

    proof fn wave_history(self,z:Self,calls:nat,canceled:nat,emitted:nat,w:T,items:Seq<T>)
        requires self.ready(),self.balance(calls,canceled,emitted) || (self.empty() && calls==0 && canceled==0 && emitted==0),
        ensures self.balance(calls,canceled,emitted),
            self.enqueued(z,w) || self.offers(z,items) ==> z.balance(calls,canceled,emitted),
            self.canceled_job(z,w) ==> z.balance(calls+1,canceled+self.live().contains(w) as nat,emitted),
            self.drained(z,items) ==> z.balance(calls,canceled,emitted+items.len()),
    {}

    spec fn packed(self,z:Self)->bool {
        &&& z.scheduled.active().is_empty() && z.canceled==0
        &&& z.order@==self.live() && z.order@.no_duplicates()
        &&& self.moves(z,self.resident() as int,self.live().len() as int,self.resident() as int,0)
    }
    spec fn packing(self,z:Self,i:int)->bool {
        let n=z.order@.len()-i;
        &&& self.well() && 0<=i<=self.order@.len() && 0<=n
        &&& z.order@.skip(n)==self.order@.take(i)
        &&& z.scheduled.active()==self.scheduled.active().difference(self.order@.skip(i).to_set())
        &&& self.live()==due(self.order@.take(i),z.scheduled.active())+z.order@.take(n)
        &&& self.moves(z,self.resident()-i,n,self.resident()-i,0)
    }

    proof fn begin(self)
        requires self.well(),
        ensures self.packing(self,self.order@.len() as int),
    {
        let p=self.order@;
        let s=self.scheduled.active();
        assert(p.take(p.len() as int) =~= p);
        assert(s =~= s.difference(p.skip(p.len() as int).to_set()));
    }

    proof fn picked(self,a:Self,b:Self,i:int,r:T,active:bool)
        requires self.packing(a,i),i>0,a.order@.last()==r,b.scheduled.active()==a.scheduled.active().remove(r),active==a.scheduled.active().contains(r),
            b.order@==if active {seq![r]+a.order@.drop_last()}else{a.order@.drop_last()},
            a.moves(b,1,active as int,1,0),
        ensures self.packing(b,i-1),
    {
        let p=self.order@;
        let s=a.scheduled.active();
        let k=i-1;
        let n=a.order@.len()-i;
        let m=b.order@.len()-k;
        assert(p.take(i) =~= p.take(k).push(r));
        last(p.take(k),s,r);
        suffix(p,k,r);
        assert(b.scheduled.active() =~= self.scheduled.active().difference(p.skip(k).to_set()));

        assert(b.order@.skip(m) =~= p.take(k));
        if active{
            let d=due(p.take(k),b.scheduled.active());
            assert(d.push(r)+a.order@.take(n) =~= d+b.order@.take(m));
        }else{
            assert(s =~= b.scheduled.active());
            assert(b.order@.take(m) =~= a.order@.take(n));
        }
    }

    proof fn finished(self,z:Self)
        requires self.packing(z,0),z.canceled==0,
        ensures self.packed(z),
    {
        let p=self.order@;
        let s=self.scheduled.active();
        if p.len()>0{restrict(p,s,p[0]);}
        assert(p.skip(0) =~= p);
        assert(self.live() =~= z.order@);
    }

    pub open spec fn canceled_job(self,z:Self,r:T)->bool {
        let removed=self.resident()-z.resident();
        let restored=self.changes(z).3;
        let scanned=removed+restored;
        &&& z.ready() && z.live()==except(self.live(),r)
        &&& removed+z.stale()==self.stale()+self.live().contains(r) as nat
        &&& 0<=restored<=removed
        &&& self.moves(z,1+scanned+restored,restored,scanned,restored)
    }

    pub open spec fn drained(self,z:Self,a:Seq<T>)->bool {
        &&& a==self.live() && a.no_duplicates() && z.ready() && z.resident()==0
        &&& self.resident()==self.stale()+a.len() && z.stale()==0
        &&& self.moves(z,self.resident() as int,a.len() as int,self.resident() as int,0)
    }

    spec fn restoring(self,z:Self,i:int,r:T)->bool {
        &&& self.ready() && 0<=i<=z.order.len() && z.order@==except(self.live(),r)
        &&& z.order@.no_duplicates() && z.scheduled.active()==z.order@.take(i).to_set()
        &&& z.canceled==0 && z.resident()<self.resident()-z.resident()
        &&& self.moves(z,1+self.resident()+i,z.resident() as int,self.resident() as int,i)
    }
    proof fn restoring_start(self)
        requires self.scheduled.active().is_empty(),
        ensures self.scheduled.active()==self.order@.take(0).to_set(),
    {assert(self.scheduled.active() =~= self.order@.take(0).to_set());}

    proof fn restored(self,i:int)
        requires i==self.order@.len(),self.order@.no_duplicates(),self.scheduled.active()==self.order@.take(i).to_set(),
        ensures self.live()==self.order@ && self.live().to_set()==self.scheduled.active(),
    {assert(self.order@.take(i) =~= self.order@);compact_order(self.order@);}
}
}
