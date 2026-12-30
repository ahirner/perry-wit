verus! {
use vstd::std_specs::hash::hash_map_inv;
use crate::relation::{FORMAL,RETURNED,GLOBAL};
broadcast use {crate::instances::previous,Seq::<_>::lemma_take_len,vstd::map_lib::lemma_submap_of_trans};
type Row=(PortId,Payload);
type Slots=Seq<OriginId>;

impl Names {
    pub(super) closed spec fn valid(self)->bool {
        &&& hash_map_inv(&self.ids)
        &&& forall |k:int| 0<=k<self.objects@.len() ==> {
            let o=#[trigger] self.objects@[k];
            k<=usize::MAX && !o.shared() && self.ids@.get(o.0)==Some(k as usize)
        }
        &&& forall |p:(u32,u32)| self.ids@.contains_key(p) ==> {
            let k=#[trigger] self.ids@[p];
            k<self.objects@.len() && self.objects@[k as int].0==p
        }
    }

}
impl PortId {
    spec fn permitted(self,n:Names,reply:bool)->bool {
        match self {
            Self::Register(r)=> !reply || r<3,
            Self::Field(k,..)=>k<n.objects@.len(),
        }
    }
}
impl Interface {
    pub(super) closed spec fn fits(self,n:Names,reply:bool)->bool {
        n.valid() && forall |i:int| 0<=i<self.0@.len() ==> {
            let (port,v)=#[trigger] self.0@[i];
            port.permitted(n,reply) && (v matches Payload::Reference(_,k) ==> k<n.objects@.len())
        }
    }
    pub(super) closed spec fn stamp(self)->Seq<Word> {
        self.0@.map_values(|e:Row| e.0.word(e.1))
    }
    proof fn congruent(self,b:Self)
        requires self.stamp()==b.stamp()
        ensures self.0@==b.0@
    {
        assert(self.0@.len()==self.stamp().len() && b.0@.len()==b.stamp().len());
        assert forall |i:int|0<=i<self.0@.len() implies #[trigger] self.0@[i]==b.0@[i] by {
            assert(self.stamp()[i]==b.stamp()[i]);
        }
    }
}
}

verus! {
type Atoms=Map<Atom,u32>;
type Links=Seq<(OriginId,Slot)>;
type Batch=(Seq<Fact>,Links);
impl Store {
    pub(super) closed spec fn valid(self)->bool {
        hash_map_inv(&self.atoms) && self.atoms@.is_injective() &&
        forall |k:Atom| self.atoms@.contains_key(k) ==> #[trigger] self.atoms@[k]<self.atoms@.len()
    }
    proof fn separate(self,v:Value,w:Value)
        requires self.valid(),self.atoms@.contains_key(v.atom()),self.atoms@.contains_key(w.atom())
        ensures (self.atoms@[v.atom()]==self.atoms@[w.atom()])==(v==w)
    {}
}
type Actual=spec_fn(int)->OriginId;
impl Binding<'_> {
    pub(super) open spec fn covers(self,n:int)->bool {
        match self {
            Self::Entry(a)=>n<=a@.len(),
            Self::Reply{site,group,..}=>site<FORMAL && group<FORMAL && n<=u32::MAX,
        }
    }
    pub(super) open spec fn image(self)->Actual {
        match self {
            Self::Entry(a)=>|i:int| a@[i],
            Self::Reply{actuals:a,group,site}=>reply(a@,group,site),
        }
    }
}
pub(super) open spec fn reply(a:Slots,g:usize,site:u32)->Actual {
    |i:int| if i<a.len() {a[i]}
        else if i==a.len() {OriginId((g as u32,u32::MAX))}
        else {OriginId((((if g==0 {GLOBAL} else {RETURNED})+site) as u32,(i-a.len()-1) as u32))}
}

/// One binding substitutes each occurrence, including both ends of a write.
struct Run { actor:InstanceId, exits:Option<[Slot;3]>, names:Names, actual:Actual }
impl Run {
    spec fn apply(self,z:Batch,e:Row,m:Atoms)->Batch {
        let v=match e.1 {
            Payload::Reference(ty,i)=>Value{ty,origin:Provenance::Object((self.actual)(i as int))},
            Payload::Atom(v)=>v,
        };
        let (q,refs,at)=match e.0 {
            PortId::Register(r)=>(z.0,z.1,match self.exits {Some(x)=>x[r as int],None=>self.actor.at(r)}),
            PortId::Field(k,p,global)=>{
                let owner=(self.actual)(k as int);
                let key=Slot(((u32::MAX-if self.exits is Some {2int} else {1int}) as u32,m[v.atom()]));
                let w=Fact::Site(Access{group:if global is Some {owner.0.0} else {0},
                    object:Object::Local(global.unwrap_or(owner)),property:p,port:Port::Write(key)});
                let refs=match e.1 {
                    Payload::Reference(_,i) if self.exits is Some=>z.1.push((self.names.objects@[i as int],key)),
                    _=>z.1,
                };
                (z.0.push(w),refs,key)
            }
        };
        (q.push(Fact::Publish(at,v)),refs)
    }
    spec fn trace(self,x:Seq<Row>,q:Seq<Fact>,m:Atoms)->Batch {
        x.fold_left((q,seq![]),|z:Batch,e:Row| self.apply(z,e,m))
    }
    spec fn issued(self,x:Seq<Row>,q:Seq<Fact>,m:Atoms,out:Batch)->bool {
        forall |a:Atoms| m<=a ==> #[trigger] self.trace(x,q,a)==out
    }
}
impl Interface {
    pub(super) closed spec fn delivery(self,d:InstanceId,e:Option<[Slot;3]>,n:Names,x:Actual,s:Store,q:Seq<Fact>)->Batch {
        Run{actor:d,exits:e,names:n,actual:x}.trace(self.0@,q,s.atoms@)
    }
}
}

verus! {
use crate::index::history;
type Sources=Seq<(u32,Slot)>;
type Log=Seq<Fact>;
struct Scan { names:Slots, values:Seq<Row>, watch:ISet<(Node,Reader)> }
impl Scan {
    spec fn load(self,p:PortId,fs:Log)->Self {
        fs.fold_left(self,|b:Self,f:Fact| {
            if let Fact::Publish(_,v)=f {
            let ids=match v.origin {
                Provenance::Object(o) if !o.shared() && !b.names.contains(o)=>b.names.push(o),
                _=>b.names,
            };
            let w=match v.origin {
                Provenance::Object(o) if !o.shared()=>Payload::Reference(v.ty,ids.index_of(o) as u32),
                _=>Payload::Atom(v),
            };
            Self{names:ids,values:b.values.push((p,w)),..b}
            } else {b}
        })
    }
    spec fn sees(self,i:Node,r:Reader)->Self {
        Self{watch:self.watch.insert((i,r)),..self}
    }
}
struct Read { log:Log, reader:Reader, cut:usize }
impl Read {
    spec fn row(self,s:Scan,p:PortId,k:Slot)->Scan {
        let n=Node::Slot(k);
        s.sees(n,self.reader).load(p,history(self.log,n))
    }
    spec fn direct(self,s:Scan,a:Sources)->Scan {
        a.fold_left(s,|b:Scan,e:(u32,Slot)|self.row(b,PortId::Register(e.0),e.1))
    }
    spec fn writes(self,s:Scan,i:usize,fs:Log)->Scan {
        fs.fold_left(s,|b:Scan,f:Fact|{
            if let Fact::Site(a)=f {if let Port::Write(k)=a.port {
            if i<self.cut && k.0.0==u32::MAX-1 {b}
            else {self.row(b,PortId::Field(i,a.property,a.destination()),k)}
            } else {b}} else {b}
        })
    }
    spec fn heap(self,s:Scan,ids:Slots)->Scan decreases ids.len() {
        if ids.len()==0 {s} else {
            let b=self.heap(s,ids.drop_last());
            let n=Node::Object(Object::Local(ids.last()));
            self.writes(b.sees(n,self.reader),(ids.len()-1) as usize,history(self.log,n))
        }
    }
}
impl Interface {
    spec fn point(self,n:Names,t:Transfer)->Scan {
        Scan{values:self.0@,names:n.objects@,watch:t.watchers()}
    }
    spec fn trace(self,x:Slots,t:Transfer,n:Names,z:Transfer,cut:usize,s:Scan,k:&TypeTable)->bool {
        t.steady(z,k) && self.point(n,z)==s &&
        x.is_prefix_of(n.objects@) && n.objects@.len()<=x.len()+self.0@.len() && self.fits(n,cut>0)
    }
    pub(super) closed spec fn observed(self,x:Slots,t:Transfer,n:Names,z:Transfer,r:Reader,cut:usize,a:Sources,k:&TypeTable)->bool {
        let q=Read{log:t.history(),reader:r,cut};
        let b=Scan{names:x,values:seq![],watch:t.watchers()};
        self.trace(x,t,n,z,cut,q.heap(q.direct(b,a),n.objects@),k)
    }
}
}
