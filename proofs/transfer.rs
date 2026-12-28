verus! {
use crate::{adapters::Trace, fact::{Facts,advance,closed,delta,delivery,interaction,frontier,incremental}, law::total, member::Key};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_any_succ, Seq::<_>::lemma_take_len,crate::law::total_update};
proof fn area(x:nat,y:nat) ensures (x+1)*y==x*y+y,y*(x+1)==y*x+y { assert((x+1)*y==x*y+y && y*(x+1)==y*x+y) by(nonlinear_arith); }
spec fn scanning<T>(a:Trace<T>,z:Trace<T>,n:nat)->bool {
    z.items==a.items && z.reads==a.reads+n && z.offers==a.offers
}
spec fn scanned<T>(a:Trace<T>,z:Trace<T>)->bool {scanning(a,z,a.items.len())}
spec fn image<T>(q:Facts,v:Seq<T>,p:spec_fn(T,Fact)->bool)->Facts {
    ISet::new(|f:Fact| q.contains(f) || exists |x:T| #[trigger] v.contains(x) && p(x,f))
}
proof fn extend<T>(q:Facts,r:Facts,z:Facts,v:Seq<T>,x:T,p:spec_fn(T,Fact)->bool)
    requires r==image(q,v,p), forall |f:Fact| #[trigger] z.contains(f) <==> r.contains(f) || p(x,f)
    ensures z==image(q,v.push(x),p)
{
    assert forall |f:Fact| z.contains(f) <==> #[trigger] image(q,v.push(x),p).contains(f) by {
        if r.contains(f) && !q.contains(f) {
            let a=choose |a:T| #[trigger] v.contains(a) && p(a,f);
            assert(v.push(x).contains(a));
        }
        if p(x,f) {assert(v.push(x).contains(x));}
        if image(q,v.push(x),p).contains(f) && !q.contains(f) {
            let a=choose |a:T| #[trigger] v.push(x).contains(a) && p(a,f);
            if a!=x {assert(v.contains(a));}
        }
    }
    assert(z =~= image(q,v.push(x),p));
}
spec fn link(a:Access,b:Access,t:&TypeTable,f:Fact)->bool {
    f matches Fact::Consume(s,Use::Copy(d)) && a.pair(b,t,s,d)
}
spec fn forward(q:Facts,r:Facts,v:Seq<Use>,d:Datum)->bool {r==image(q,v,|u,f| delivery(u,d,f))}
spec fn replayed(q:Facts,r:Facts,v:Seq<Datum>,u:Use)->bool {r==image(q,v,|d,f| delivery(u,d,f))}
spec fn paired(q:Facts,r:Facts,v:Seq<Access>,a:Access,t:&TypeTable)->bool {r==image(q,v,|b,f| link(a,b,t,f))}

impl Summary {
    spec fn literals(self,q:Facts,b:&Binding<InventoryId>,n:nat)->Facts decreases n {
        if n==0 {q} else {
            let (r,x)=self.constants@[n-1];
            self.literals(q,b,(n-1) as nat).insert(Fact::Publish(b.places@[r as int],Datum::Value(x)))
        }
    }
    spec fn created(self,q:Facts,b:&Binding<InventoryId>,k:nat,n:nat)->Facts decreases n {
        if n==0 {q} else {
            let (r,ty)=self.allocations@[n-1];
            let origin=Provenance::Object(OriginId((k+n-1) as u32));
            self.created(q,b,k,(n-1) as nat).insert(Fact::Publish(b.places@[r as int],Datum::Value(Value{ty,origin})))
        }
    }
    pub(super) open spec fn defined(self)->bool {
        &&& self.signature()
        &&& forall |i:int| 0<=i<self.constants@.len() ==> {
            let (r,x)=#[trigger] self.constants@[i];
            r<self.size && !(x.origin is Object)
        }
        &&& forall |i:int| 0<=i<self.allocations@.len() ==> (#[trigger] self.allocations@[i]).0<self.size
        &&& forall |i:int| 0<=i<self.actions@.len() ==> crate::relation::defined(#[trigger] self.actions@[i],self.size as nat)
        &&& forall |i:int| 0<=i<self.members@.len() ==> {
            let m=#[trigger] self.members@[i];
            let p=match m.port {crate::member::Port::Read(r)|crate::member::Port::Write(r)=>r};
            m.base<self.size && m.receiver<self.size && p<self.size && (m.key matches Key::Computed(k) ==> k<self.size)
        }
    }
}
impl Row {
    spec fn raw(self)->Seq<(Part,Property)> {
        match self.descriptors { Some(x)=>x@.items,None=>Seq::empty() }
    }
    spec fn probes(self)->nat {
        self.exports@.offers+self.consumers@.offers+match self.descriptors {None=>0nat,Some(log)=>log@.offers}
    }
    spec fn matches(self)->nat {self.exports@.items.len()*self.consumers@.items.len()+self.raw().len()}
    spec fn room(self)->nat {
        (3*usize::MAX-self.raw().len()-self.exports@.items.len()-self.consumers@.items.len()) as nat
    }
    spec fn valid(self)->bool {
        &&& self.raw().no_duplicates() && self.exports@.items.no_duplicates() && self.consumers@.items.no_duplicates()
        &&& self.raw().len()<=usize::MAX && self.exports@.items.len()<=usize::MAX && self.consumers@.items.len()<=usize::MAX
        &&& self.readers@.no_duplicates()
    }
    spec fn balance(self)->int {
        self.exports@.items.len()*self.consumers@.items.len()-self.exports@.reads-self.consumers@.reads
    }
}

impl Transfer {
    spec fn row(self,i:InventoryId)->Row { self.rows@[i.0 as int] }
    spec fn log(self,o:Object)->AccessLog {
        match o {Object::Local(i)=>self.objects@[i.0 as int],Object::Exposed=>self.exposed}
    }
    spec fn local(self,o:Object)->bool {o matches Object::Local(i) ==> i.0<self.objects@.len()}
    spec fn fits(self,f:Fact)->bool {f.fits(self.rows@.len(),self.objects@.len())}
    spec fn has(self,f:Fact)->bool {
        match f {
            Fact::Publish(i,d)=>i.0<self.rows@.len() && self.row(i).exports@.items.contains(d),
            Fact::Consume(i,u)=>i.0<self.rows@.len() && self.row(i).consumers@.items.contains(u),
            Fact::Declare(i,p,k)=>i.0<self.rows@.len() && self.row(i).raw().contains((p,k)),
            Fact::Site(a)=>self.local(a.object) && self.log(a.object)@.contains(a),
        }
    }
    pub(super) closed spec fn facts(self)->Facts {ISet::new(|f:Fact|self.has(f))}
    spec fn room(self)->nat {
        total(self.rows@,|r:Row|r.room())+total(self.objects@,|l:AccessLog|(usize::MAX-l@.len()) as nat)+
            (usize::MAX-self.exposed@.len()) as nat
    }
    spec fn probes(self)->nat {
        total(self.rows@,|r:Row| r.probes())+total(self.objects@,|l:AccessLog| l.probes())+self.exposed.probes()
    }
    spec fn matches(self,t:&TypeTable)->nat {
        total(self.rows@,|r:Row| r.matches())+total(self.objects@,|l:AccessLog| l.matches(t))+self.exposed.matches(t)
    }
    spec fn cost(self,z:Self,q:Agenda,r:Agenda,t:&TypeTable)->bool {
        z.probes()+self.matches(t)+r.size()<=self.probes()+z.matches(t)+q.size()
    }
    spec fn sound(self,o:Object)->bool {
        let l=self.log(o);
        l@.len()<=usize::MAX && l@.no_duplicates() && (forall |a:Access| #[trigger] l@.contains(a) ==> a.object==o)
    }
    spec fn indexed(self,t:&TypeTable)->bool {
        forall |o:Object| self.local(o) ==> (#[trigger] self.log(o)).valid(t)
    }
    spec fn valid(self)->bool {
        &&& self.ready.sound()
        &&& forall |i:int| 0<=i<self.rows@.len() ==> (#[trigger] self.rows@[i]).valid()
        &&& forall |o:Object| self.local(o) ==> #[trigger] self.sound(o)
        &&& forall |f:Fact| #[trigger] self.has(f) ==> self.fits(f)
    }
    pub(super) open spec fn can_row(self)->bool { self.size()<=u32::MAX }
    pub(super) closed spec fn can_object(self)->bool { self.objects@.len()<=u32::MAX }
    pub(super) closed spec fn can_take(self)->bool { self.ready.sound() }
    pub(super) closed spec fn live(self,i:InventoryId)->bool { i.0<self.rows@.len() }
    pub closed spec fn initial(self)->bool {(forall |t:&TypeTable| #[trigger] self.indexed(t)) && self.valid() && self.facts() =~= ISet::empty() && self.ready@ =~= ISet::empty()}
    spec fn same(self,z:Self)->bool {self.rows@.len()==z.rows@.len() && self.objects@.len()==z.objects@.len()}
    spec fn listens(self,i:InventoryId,r:Reader)->bool {i.0<self.rows@.len() && self.row(i).readers@.contains(r)}
    spec fn informs(self,z:Self,t:&TypeTable)->bool {
        &&& self.same(z) && self.ready@<=z.ready@
        &&& forall |i:InventoryId,r:Reader| #[trigger] self.listens(i,r) ==> z.listens(i,r) && (z.ready@.contains(r) ||
            self.row(i).raw()==z.row(i).raw() && self.row(i).exports@.items==z.row(i).exports@.items)
        &&& forall |i:int| 0<=i<self.rows@.len() ==> (#[trigger] z.rows@[i]).balance()==self.rows@[i].balance()
        &&& crate::work() ==> forall |o:Object| self.local(o) ==> #[trigger] z.log(o).reads()+self.log(o).matches(t)==self.log(o).reads()+z.log(o).matches(t)
    }
    spec fn offer(self,q:Facts,a:Fact,t:&TypeTable)->Facts {
        if self.has(a) {q} else {match a {
            Fact::Publish(i,d) => image(q,self.row(i).consumers@.items,|u,f|delivery(u,d,f)),
            Fact::Consume(i,u) => image(q,self.row(i).exports@.items,|d,f|delivery(u,d,f)),
            Fact::Declare(i,p,k) => q.insert(crate::fact::projection(i,p,k)),
            Fact::Site(x) => image(q,self.log(x.object)@.filter(|b:Access|x.candidate(t,b)),|b,f|link(x,b,t,f)),
        }}
    }
    proof fn whole_delta(self,q:Facts,a:Fact,t:&TypeTable)
        requires self.valid(),self.fits(a)
        ensures forall |f:Fact| #[trigger] self.offer(q,a,t).contains(f) <==> q.contains(f) || delta(t,self.facts(),a,f)
    {
        let w=self.facts();
        let r=self.offer(q,a,t);
        assert(w.contains(a)==self.has(a));
        assert forall |f:Fact| #[trigger] r.contains(f) <==> q.contains(f) || delta(t,w,a,f) by {
            if !self.has(a) && !q.contains(f) {
                if delta(t,w,a,f) && !interaction(t,a,a,f) {
                    let b=choose |b:Fact| w.contains(b) && #[trigger] interaction(t,a,b,f);
                    assert(self.has(b));
                    match (a,b) {
                        (Fact::Publish(i,d),Fact::Consume(_,u)) => {assert(self.row(i).consumers@.items.contains(u));}
                        (Fact::Consume(i,u),Fact::Publish(_,d)) => {assert(self.row(i).exports@.items.contains(d));}
                        (Fact::Site(x),Fact::Site(y)) => {
                            if let Fact::Consume(s,Use::Copy(d))=f {
                                x.covers_pair(y,t,s,d);
                                let v=self.log(x.object)@;
                                v.lemma_filter_contains(|b:Access|x.candidate(t,b),v.index_of(y));
                                assert(link(x,y,t,f));
                            }
                        }
                        _ => {}
                    }
                }
                if r.contains(f) {
                    match a {
                        Fact::Publish(i,d) => {
                            let u=choose |u:Use| #[trigger] self.row(i).consumers@.items.contains(u) && delivery(u,d,f);
                            assert(w.contains(Fact::Consume(i,u)));
                            assert(interaction(t,a,Fact::Consume(i,u),f));
                        }
                        Fact::Consume(i,u) => {
                            let d=choose |d:Datum| #[trigger] self.row(i).exports@.items.contains(d) && delivery(u,d,f);
                            assert(w.contains(Fact::Publish(i,d)));
                            assert(interaction(t,a,Fact::Publish(i,d),f));
                        }
                        Fact::Site(x) => {
                            let v=self.log(x.object)@;
                            let pred=|b:Access|x.candidate(t,b);
                            let y=choose |y:Access| #[trigger] v.filter(pred).contains(y) && link(x,y,t,f);
                            v.lemma_filter_contains_rev(pred,y);
                            assert(w.contains(Fact::Site(y)));
                            assert(interaction(t,a,Fact::Site(y),f));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    proof fn deliverable(self,a:Fact,b:Fact,f:Fact,t:&TypeTable)
        requires self.fits(a),self.fits(b),interaction(t,a,b,f)
        ensures self.fits(f)
    {
        match (a,b) {
            (Fact::Publish(_,d),Fact::Consume(_,u))|(Fact::Consume(_,u),Fact::Publish(_,d))=>{
                if let (Use::Select(k,p,port),Datum::Value(v))=(u,d) {
                    let o=choose |o:Object| #[trigger] crate::member::identifies(v,o) && f==match k {
                        Key::Fixed(n)=>Fact::Site(Access{object:o,property:crate::property::Selector::Member(p,n),port}),
                        Key::Computed(i)=>Fact::Consume(i,Use::Name(o,p,port)),
                    };
                    assert(self.local(o));
                }
            }
            _=>{}
        }
    }
    proof fn advance(self,z:Self,q:Agenda,r:Agenda,a:Fact,t:&TypeTable,start:Facts)
        requires self.added(z,q,r,a,t),self.valid(),self.fits(a),
            frontier(t,start,self.facts(),q@.insert(a)),
            forall |f:Fact| #[trigger] q@.contains(f) ==> self.fits(f)
        ensures z.running(r,t,start)
    {
        let w=self.facts();
        advance(t,start,w,a,q@,r@);
        assert forall |f:Fact| #[trigger] r@.contains(f) implies z.fits(f) by {
            if !q@.contains(f) {
                if interaction(t,a,a,f) { self.deliverable(a,a,f,t); }
                else {
                    let b=choose |b:Fact| w.contains(b) && #[trigger] interaction(t,a,b,f);
                    assert(self.has(b));
                    self.deliverable(a,b,f,t);
                }
            }
            assert(self.fits(f));
        }
    }
    spec fn added(self,z:Self,q:Agenda,r:Agenda,a:Fact,t:&TypeTable)->bool {
        &&& z.indexed(t) && z.valid() && self.informs(z,t) && z.facts() =~= self.facts().insert(a)
        &&& forall |f:Fact| #[trigger] r@.contains(f) <==> q@.contains(f) || delta(t,self.facts(),a,f)
        &&& z.probes()==self.probes()+1 && self.matches(t)+r.size()<=z.matches(t)+q.size()
        &&& if self.has(a) { z.room()==self.room() && q.size()==r.size() }
            else {z.room()+1==self.room()}
    }
    spec fn running(self,q:Agenda,t:&TypeTable,s:Facts)->bool {
        self.indexed(t) && self.valid() && frontier(t,s,self.facts(),q@) && forall |f:Fact| #[trigger] q@.contains(f) ==> self.fits(f)
    }
    pub(super) closed spec fn start(self,q:Agenda,t:&TypeTable)->bool {
        self.indexed(t) && self.valid() && closed(t,self.facts()) && forall |f:Fact| #[trigger] q@.contains(f) ==> self.fits(f)
    }
    pub(super) closed spec fn size(self)->nat { self.rows@.len() }
    pub(super) closed spec fn room_for(self,s:&Summary)->bool {
        self.space_for(s.size as nat) && self.objects@.len()+s.allocations@.len()<=u32::MAX
    }
    pub(super) open spec fn installed(self,z:Self,q:Agenda,out:Agenda,s:&Summary,b:Binding<InventoryId>,t:&TypeTable)->bool {
        z.start(out,t) && b.fresh(self.size(),s.size as nat) && z.size()==self.size()+s.size+4 && z.size()<=u32::MAX &&
        self.initialized(z,q,out,s,b)
    }
    pub(super) closed spec fn initialized(self,z:Self,q:Agenda,out:Agenda,s:&Summary,b:Binding<InventoryId>)->bool {
        &&& self.facts()==z.facts() && z.objects@.len()==self.objects@.len()+s.allocations@.len()
        &&& exists |p:Agenda| #[trigger] p.body(out,&b,s.actions@,s.members@,true) &&
            p@==s.created(s.literals(q@,&b,s.constants@.len()),&b,self.objects@.len(),s.allocations@.len())
    }
    pub(super) closed spec fn executed(self,z:Self,q:Agenda,d:Dispatch,t:&TypeTable)->bool {
        exists |all:Agenda| #[trigger] d.submitted(q,all) && self.saturated(z,all,t)
    }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.indexed(t) && z.probes()+self.matches(t)<=self.probes()+z.matches(t)+q.size() && z.valid() && self.informs(z,t) && incremental(t,self.facts(),q@,z.facts())
    }
    proof fn grew(self,z:Self)
        requires self.rows@.len()<=z.rows@.len(),self.objects@.len()<=z.objects@.len(),self.ready==z.ready,
            self.facts()==z.facts(), self.valid() ==> forall |i:int| 0<=i<z.rows@.len() ==> (#[trigger] z.rows@[i]).valid(),
            forall |o:Object| z.local(o) ==> if self.local(o) { (#[trigger] z.log(o))==self.log(o) }
                else {z.log(o)@.len()==0 && forall |t:&TypeTable| #[trigger] z.log(o).valid(t)}
        ensures self.valid() ==> z.valid(),forall |t:&TypeTable| #[trigger] self.indexed(t) ==> z.indexed(t)
    {
        assert forall |t:&TypeTable| #[trigger] self.indexed(t) implies z.indexed(t) by {
            assert forall |o:Object| z.local(o) implies (#[trigger] z.log(o)).valid(t) by {
                if self.local(o) {assert(self.log(o).valid(t));}
            }
        }
        if self.valid() {
            assert forall |o:Object| z.local(o) implies #[trigger] z.sound(o) by {
                if self.local(o) {assert(self.sound(o));}
            }
            assert forall |f:Fact| #[trigger] z.has(f) implies z.fits(f) by {assert(z.facts().contains(f)); assert(self.facts().contains(f));}
        }
    }
    pub(super) closed spec fn space_for(self,n:nat)->bool { self.rows@.len()+n+4<=u32::MAX }
    spec fn reserved(self,z:Self,n:nat)->bool {
        &&& z.rows@.len()==self.rows@.len()+n && z.objects==self.objects
        &&& forall |t:&TypeTable| #[trigger] self.indexed(t) ==> z.indexed(t)
        &&& self.valid() ==> z.valid() && self.facts() =~= z.facts()
    }
    pub(super) closed spec fn bound(self,z:Self,b:Binding<InventoryId>,n:nat)->bool {
        self.reserved(z,n+4) && b.fresh(self.rows@.len(),n)
    }
    pub(super) closed spec fn allocated(self,z:Self,i:InventoryId)->bool {
        &&& i.0==self.rows@.len() && z.rows@.len()==i.0+1 && z.objects==self.objects
        &&& forall |t:&TypeTable| #[trigger] self.indexed(t) ==> z.indexed(t)
        &&& self.valid() ==> z.valid() && self.facts() =~= z.facts()
    }
    pub(super) proof fn vacant(self,z:Self,q:Agenda,t:&TypeTable,u:InventoryId)
        requires self.allocated(z,u),self.start(q,t)
        ensures u.0==self.size(),z.live(u),z.start(q,t)
    {}
    pub(super) closed spec fn created(self,z:Self,i:OriginId)->bool {
        &&& i.0==self.objects@.len() && z.objects@.len()==i.0+1 && z.rows==self.rows
        &&& forall |t:&TypeTable| #[trigger] self.indexed(t) ==> z.indexed(t)
        &&& self.valid() ==> z.valid() && self.facts() =~= z.facts()
    }
    pub(super) closed spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
        &&& match out { Some(r)=>self.ready@.contains(r) && z.ready@ =~= self.ready@.remove(r), None=>self.ready@ =~= ISet::empty() }
    }
    pub(super) closed spec fn observed(self,z:Self,i:InventoryId,r:Reader,out:Evidence)->bool {
        let v=self.row(i).exports@.items;
        &&& z.facts() =~= self.facts() && z.listens(i,r)
        &&& forall |t:&TypeTable| #[trigger] self.indexed(t) ==> z.indexed(t)
        &&& self.valid() ==> z.valid()
        &&& forall |j:InventoryId,s:Reader| #[trigger] z.listens(j,s) <==> (j==i && s==r) || self.listens(j,s)
        &&& out is Pending <==> v.len()==0
        &&& out == (if v.len()==0 {Evidence::Pending} else if v.len()==1 {match v[0] {Datum::Value(x)=>Evidence::One(x),_=>Evidence::Mixed}} else {Evidence::Mixed})

    }
    pub(super) closed spec fn handoff(self,z:Self,owner:InstanceId,c:Element,r:ListResult,out:ExportRoot)->bool {
        let xs=self.row(c.slot).exports@.items;
        let same=r.returned==Provenance::Object(c.object) && r.layout==r.required;
        &&& z.facts() =~= self.facts() && z.listens(c.slot,Reader::Body(owner))
        &&& out==ExportRoot::Function(owner) <==> same && xs.len()==1 && (xs[0] matches Datum::Value(v) && v.ty==r.element)
        &&& out!=ExportRoot::Function(owner) ==> out==ExportRoot::Adapter{target:crate::hir_compat::Target::Function(owner),params:r.params,result:r.required}
    }
}
}
