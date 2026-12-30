verus! {
type Batch=Seq<Fact>;
type Ports=Seq<(u32,Slot)>;
use crate::instances::Code;


spec fn positions(id:InstanceId,n:nat)->Seq<OriginId> {
    Seq::new(n,|i:int|OriginId(((FORMAL+id.0) as u32,i as u32)))
}
spec fn wire(id:InstanceId,a:Ports,e:Seq<Slot>,q:Batch)->Batch {
    let v=a.fold_left(q,|u:Batch,p:(u32,Slot)|u.push(Fact::Consume(p.1,Use::Copy(id.at(p.0)))));
    e.fold_left(v,|u:Batch,k:Slot|u.push(Fact::Consume(id.ports()[u.len()-v.len()].1,Use::Copy(k))))
}
spec fn tasks(id:InstanceId,n:nat)->ISet<Reader> {
    ISet::new(|r:Reader|r.0==id && r.1<n)
}
impl Summary {
    spec fn launch(self,t:&TypeTable,id:InstanceId,g:usize,p:Batch)->Batch {
        let q=p+self.seeds(id,OriginId::module(g));
        if self.contract matches Some(c) && t.form(c.result) matches TyKind::Fixed(Aggregate::Array(_)) {
            q.push(Fact::Consume(id.address(Place::Result),
                Use::Select(0,Key::Fixed(Property::Element),Part::Data,Port::Read(id.at((u32::MAX-5) as u32)))))
        } else {q}
    }
}
}

verus! {
use vstd::std_specs::hash::hash_map_inv;
broadcast use {Seq::<_>::lemma_take_len,vstd::std_specs::vec::lemma_vec_obeys_deep_eq,vstd::std_specs::vec::lemma_vec_obeys_view_eq};
type Templates=Seq<TemplateId>;
type Request=(u32,bool,usize,Seq<crate::packet::Word>);
impl Tables {
    spec fn index(self)->Map<Request,u32> { self.memo.deep_view() }
    spec fn ask(self,t:TemplateId,p:Option<InstanceId>,n:Names,x:Interface)->Request {
        match p {
            Some(i)=>(t.0,false,self.cells@[i.0 as int].group,seq![]),
            None=>(t.0,true,n.objects@.len() as usize,x.stamp()),
        }
    }
    spec fn lookup(self,f:Templates,k:Request)->Option<u32> {
        if !k.1 && k.2>0 && f[k.2 as int].0==k.0 {Some(k.2 as u32)} else {self.index().get(k)}
    }
    spec fn valid(self,f:Templates)->bool {
        &&& 0<self.cells@.len()==f.len()<=FORMAL
        &&& hash_map_inv(&self.memo) && self.store.valid()
        &&& forall |i:int|0<=i<f.len() ==> {
            let c=#[trigger] self.cells@[i];
            let g=c.group;
            &&& c.names.valid() && c.formals<=c.names.objects@.len() && g<=i
            &&& g>0 ==> self.cells@[g as int].group==g && self.index().values().contains(g as u32)
        }
        &&& forall |k:Request| self.index().contains_key(k) ==> {
            let i=#[trigger] self.index()[k] as int;
            let c=self.cells@[i];
            &&& i<f.len() && f[i].0==k.0
            &&& if k.1 {c.group==i && c.formals==k.2+1}
                else {c.group==k.2 && (k.2==0 || k.2<i) && k.3.len()==0}
        }
    }
}
impl Kernel {
    spec fn fired(self,z:Self,id:InstanceId,s:Summary,t:&TypeTable,g:usize,p:Batch)->bool {
        &&& z.rows==Transfer{ready:z.rows.ready,..self.rows} && z.rows.ready.sound()
        &&& z.rows.ready@==self.rows.ready@.union(tasks(id,s.calls@.len()))
        &&& z.agenda@==s.launch(t,id,g,p)
    }
    spec fn entered(self,z:Self,a:Tables,b:Tables,s:Summary,t:&TypeTable,k:Request,n:Names,x:Interface,id:InstanceId)->bool {
        let i=id.0 as int;
        let f=self.frames.items@;
        let h=z.frames.items@;
        let c=b.cells@[i];
        let g=if k.1 {id.0 as usize} else {k.2};
        &&& b.valid(h) && z.frames.edges==self.frames.edges
        &&& i<h.len() && h[i].0==k.0 && b.lookup(h,k)==Some(id.0)
        &&& if a.lookup(f,k) is Some {self==z && a==b}
        else {
            &&& i==f.len() && h==f.push(TemplateId(k.0))
            &&& b.index()==a.index().insert(k,id.0) && b.cells@==a.cells@.push(c)
            &&& c.group==g && c.formals==c.names.objects@.len() && a.store.atoms@<=b.store.atoms@
            &&& c.names.objects@==if k.1 {positions(id,k.2 as nat).push(OriginId((id.0,u32::MAX)))} else {seq![]}
            &&& self.fired(z,id,s,t,g,if k.1 {
                x.delivery(id,None,n,|j:int|c.names.objects@[j],b.store,self.agenda@).0
            } else {self.agenda@})
        }
    }
}
}

verus! {
use vstd::set_lib::{set_int_range,lemma_map_size,lemma_len_subset};
impl Tables {
    spec fn permitted(self,f:Templates,r:int,inputs:Set<Option<Request>>)->bool {
        &&& 0<r<=f.len()
        &&& forall |i:int|r<=i<f.len() ==>
            self.lookup(f,(f[i].0,false,(#[trigger] self.cells@[i]).group,seq![]))==Some(i as u32)
        &&& inputs.contains(None) && forall |k:Request| self.index().contains_key(k) && k.1 ==>
            #[trigger] inputs.contains(Some(k))
    }
    spec fn instances(self,f:Templates,r:int,t:TemplateId)->Set<int> {
        set_int_range(r,f.len() as int).filter(|i:int| f[i]==t)
    }
    /// The root group and each admissible input pay once per recursive member.
    proof fn budget(self,f:Templates,r:int,t:TemplateId,inputs:Set<Option<Request>>)
        requires self.valid(f),self.permitted(f,r,inputs)
        ensures self.instances(f,r,t).len()<=inputs.len()
    {
        let domain=self.instances(f,r,t);
        let bill=|i:int|{
            let g=self.cells@[i].group;
            if g==0 {None}else{Some(choose |k:Request|self.index().contains_key(k) && self.index()[k]==g as u32)}
        };
        assert(domain.injective_on(bill));
        lemma_map_size(domain,domain.map(bill),bill);
        assert forall |b:Option<Request>|domain.map(bill).contains(b) implies inputs.contains(b) by {
            let i=choose |i:int|domain.contains(i) && bill(i)==b;
            let g=self.cells@[i].group;
            if let Some(k)=b {assert(self.index()[k]==g && self.index().contains_key(k));}
        }
        lemma_len_subset(domain.map(bill),inputs);
    }
}
}
verus! {
struct Step { before:Kernel, after:Kernel, started:Tables, input:Names, request:Interface, reply:Interface }
impl Kernel {
    spec fn done(self,z:Self,a:Tables,b:Tables,c:Code,groups:Seq<usize>,r:Reader,t:&TypeTable,k:TemplateId,p:Step)->bool {
        let s=(r.0.0,r.1);
        let edges=z.frames.edges;
        let e=edges.read(s).unwrap();
        let i=e.target.0 as int;
        let h=self.frames.items@[s.0 as int].0 as int;
        let v=Invocation{caller:r.0,site:&c[h].calls@[s.1 as int],template:k,body:&c[k.0 as int]};
        let args=v.inputs(v.length());
        let local=groups[h]==groups[k.0 as int];
        let key=a.ask(k,if local {Some(r.0)}else{None},p.input,p.request);
        let y=p.after;
        let u=p.started;
        let m=p.before;
        &&& m.frames==self.frames && m.agenda@==v.channels(self.agenda@)
        &&& m.entered(y,a,u,*v.body,t,key,p.input,p.request,e.target)
        &&& z.frames.items==y.frames.items && edges.read(s) is Some
        &&& self.frames.edges.stable(edges) && forall |j:crate::instances::Site| j!=s ==>
            #[trigger] edges.read(j)==self.frames.edges.read(j)
        &&& b.index()==u.index()
        &&& forall |root:int,inputs:Set<Option<Request>>|a.permitted(self.frames.items@,root,inputs) &&
            (local || inputs.contains(Some(key))) ==> #[trigger] b.permitted(z.frames.items@,root,inputs)
        &&& if local {
            &&& m.rows==self.rows && z.rows==y.rows && b==u
            &&& e.inputs@.len()==0 && e.fields@.len()==0
            &&& z.agenda@==wire(e.target,args,v.exits(),y.agenda@)
        } else {
            let from=u.cells@[i];
            let to=b.cells@[i];
            let slot=edges.address(s).unwrap() as u32;
            let ids=crate::packet::reply(e.inputs@,a.cells@[s.0 as int].group,slot);
            &&& p.request.observed(seq![],self.rows,p.input,m.rows,r,0,args,t)
            &&& e.inputs@==p.input.objects@
            &&& b.cells@==u.cells@.update(i,to) && to.group==from.group && to.formals==from.formals
            &&& p.reply.observed(from.names.objects@,y.rows,to.names,z.rows,r,from.formals,e.target.ports(),t)
            &&& p.reply.delivery(r.0,Some(array(v.exits())),to.names,ids,b.store,y.agenda@)==
                (z.agenda@,e.fields@)
        }
    }
}
spec fn array(v:Seq<Slot>)->[Slot;3] {[v[0],v[1],v[2]]}
}

verus! {
use crate::instances::Site;
struct Walk{f:Frames,c:Code,roots:usize}
impl Walk {
    #[verifier::opaque]
    spec fn incoming(self,i:int,s:Site)->bool {
        self.f.edges.read(s) matches Some(e) && e.target.0==i && e.inputs@.len()>0
    }
    spec fn final_state(self,a:Activity,ok:bool)->bool {
        exists |q:Seq<u32>|#[trigger] self.reached(a,q,q.len() as int,0,ok)
    }
    spec fn closed(self,x:ISet<u32>)->bool {
        &&& forall |i:u32| i<self.roots ==> #[trigger] x.contains(i)
        &&& forall |s:Site|self.f.site(self.c,s) && x.contains(s.0) ==>
            (#[trigger] self.f.edges.read(s) matches Some(e) ==> x.contains(e.target.0))
    }
    spec fn reached(self,a:Activity,q:Seq<u32>,d:int,j:int,ok:bool)->bool {
        let seen=|s:Site|self.f.site(self.c,s) &&
            (q.take(d).contains(s.0) || d<q.len() && q[d]==s.0 && s.1<j);
        &&& a.0@.len()==self.f.items@.len() && q.no_duplicates() && 0<=d<=q.len()
        &&& forall |i:u32|i<self.roots ==> #[trigger] q.contains(i)
        &&& forall |i:u32| #[trigger] q.contains(i) ==
            (i<a.0@.len() && a.0@[i as int] !is Dormant)
        &&& forall |i:u32,x:ISet<u32>| #[trigger] self.closed(x) && #[trigger] q.contains(i) ==> x.contains(i)
        &&& ok==(forall |s:Site|seen(s) ==> #[trigger] self.f.edges.read(s) is Some)
        &&& forall |s:Site|seen(s) ==> (#[trigger] self.f.edges.read(s) matches Some(e) ==>
            q.contains(e.target.0) && (e.inputs@.len()>0 ==> a.0@[e.target.0 as int] is Via))
        &&& forall |i:int|0<=i<a.0@.len() ==> (#[trigger] a.0@[i] matches Ingress::Via(o,k) ==>
            seen((o.0,k)) && self.incoming(i,(o.0,k)))
    }
}
}
