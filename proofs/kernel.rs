verus! {
use crate::{sharing,law::{reachable,follow,Rule},transfer::count};
use vstd::std_specs::hash::hash_map_inv;
type Code=Seq<Summary>;
spec fn requested(d:&Dispatch,rows:Transfer,begin:usize,reader:Reader,o:InstanceId,j:usize,t:TemplateId)->bool {
    reader==Reader(o,j) && o.0<begin && j<d.summary(o.0 as int).callbacks@.len() &&
    !d.frames.callbacks@.contains_key((o.0,j)) && t.0<d.code@.len() &&
    rows.at(o.at(d.summary(o.0 as int).callbacks@[j as int].arguments@[0])).names(d.types,t)
}
struct Cut {
    frames:Frames, agenda:Agenda, log:Seq<crate::fact::Fact>, begin:int, left:nat,
}
struct Policy<'a> {
    code:&'a [Summary], types:&'a TypeTable, mask:Seq<bool>, roots:nat, budget:nat,
}
impl<'a> Policy<'a> {
    spec fn dispatch(self,f:Frames)->Dispatch<'a> { Dispatch{frames:&f,types:self.types,code:self.code} }
    spec fn fits(self,f:Frames)->bool {
        &&& f.targets@.len()<=self.budget && f.callbacks@.len()<=self.budget
        &&& self.roots<=f.items@.len()<=self.roots+f.targets@.len()+f.callbacks@.len()
        &&& f.items@.len()<=u32::MAX+1
    }
    spec fn wave(self,a:Cut,b:Cut,s:Transfer,q:Agenda,w:Transfer,r:Transfer)->bool {
        let d=self.dispatch(b.frames);
        &&& b.begin==b.frames.items@.len() && b.agenda.size()==0 && d.ready() && b.frames.total(self.code@,self.roots)
        &&& b.frames.placed(a.frames,self.code@,self.mask,self.roots,self.budget,false)
        &&& d.submitted(a.agenda,q,a.begin) && d.fixed(a.begin,s.facts(),a.agenda,w.facts())
        &&& crate::fact::sourced(self.types,s.facts().union(q@),w.facts())
        &&& s.history()==a.log && s.start(self.types) && s.saturated(w,q,self.types)
        &&& w.steady(r) && r.history()==b.log && r.registered(&d,a.begin,b.begin,0)
        &&& b.left+count(&d,b.begin)==a.left+count(&d,a.begin)
    }
    spec fn slot(self,f:Frames,i:u32,j:usize)->crate::Slot {
        InstanceId(i).at(self.dispatch(f).summary(i as int).callbacks@[j as int].arguments@[0])
    }
    spec fn link(self,a:Cut,b:Cut,i:u32,j:usize)->bool {
        let d=self.dispatch(b.frames);
        let id=InstanceId(a.frames.items@.len() as u32);
        let callee=b.frames.items@[id.0 as int];
        let call=d.via(i as int,j as int,id);
        &&& b.begin==a.begin && b.log==a.log && b.left==a.left
        &&& i<a.begin && j<d.summary(i as int).callbacks@.len()
        &&& crate::index::evidence(crate::index::published(a.log,self.slot(a.frames,i,j))).names(self.types,callee)
        &&& !a.frames.callbacks@.contains_key((i,j))
        &&& b.frames.callbacks@==a.frames.callbacks@.insert((i,j),id)
        &&& b.frames.items@==a.frames.items@.push(callee) && b.frames.targets==a.frames.targets
        &&& call.bound(a.agenda,b.agenda,call.length())
    }
    spec fn next(self,a:Cut,b:Cut)->bool {
        self.fits(b.frames) && (
                (exists |s:Transfer,q:Agenda,w:Transfer,r:Transfer| #[trigger] self.wave(a,b,s,q,w,r)) ||
                (exists |i:u32,j:usize| #[trigger] self.link(a,b,i,j))
        )
    }
    #[verifier::opaque]
    spec fn rules(self,start:Kernel)->Rule<Cut> {
        |b:Cut,p:Option<Cut>| match p {
            None=>b.begin==0 && b.left==self.budget && b.frames.roots() && b.frames.items@==start.frames.items@
                && b.agenda@==start.agenda@ && b.log==start.rows.history(),
            Some(a)=>self.next(a,b),
        }
    }
    spec fn covered(self,x:Kernel,i:u32,j:usize)->bool {
        let p=self.slot(x.frames,i,j);
        let r=Reader(InstanceId(i),j);
        &&& x.rows.listens(p,r)
        &&& x.rows.pending().contains(r) || x.frames.callbacks@.contains_key((i,j)) ||
            forall |k:TemplateId| k.0<self.code@.len() ==> !#[trigger] x.rows.at(p).names(self.types,k)
    }
    spec fn live(self,start:Kernel,x:Kernel,i:int,left:nat)->bool {
        let f=x.frames;
        &&& self.fits(f) && left<=self.budget && f.known(self.code@)
        &&& hash_map_inv(&f.callbacks) && f.separate(self.roots)
        &&& f.active(self.code@,self.mask,self.roots,i) && x.rows.start(self.types)
        &&& left+count(&self.dispatch(f),i)==self.budget
        &&& reachable(self.rules(start),x.cut(i,left))
        &&& forall |k:u32,h:usize| k<i && h<self.dispatch(f).summary(k as int).callbacks@.len() ==> #[trigger] self.covered(x,k,h)
    }
}
impl Frames {
    pub(super) closed spec fn prepared(self,c:Code)->bool {
        &&& self.roots() && 0<self.items@.len()<=u32::MAX && hash_map_inv(&self.callbacks)
        &&& self.known(c) && sharing::defined(c) && c.len()<=u32::MAX+1
        &&& forall |i:int| 0<=i<c.len() ==> (#[trigger] c[i]).defined()
    }
}
impl Kernel {
    spec fn cut(self,i:int,left:nat)->Cut {
        Cut{frames:self.frames,agenda:self.agenda,log:self.rows.history(),begin:i,left}
    }
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        self.frames.prepared(c) && self.rows.start(t) && self.agenda@==ISet::empty() && self.rows.history()==Seq::empty()
    }
    #[verifier::opaque]
    spec fn issued<I:Interner>(self,z:Self,p:Policy,w:Transfer,xs:Seq<FramePlan>,left:nat)->bool {
        let d=p.dispatch(z.frames);
        &&& p.live(self,Kernel{frames:z.frames,rows:w,agenda:z.agenda},z.frames.items@.len() as int,left)
        &&& d.ready() && d.resolved() && z.agenda.size()==0 && w.pending()==ISet::empty()
        &&& w.approved(d) && w.handoff::<I>(z.rows,&d,xs) && d.planned(xs)
    }
    spec fn obstruction(self,z:Self,p:Policy)->bool {
        let f=z.frames;
        let d=p.dispatch(f);
        ||| f.targets@.len()==p.budget || f.items@.len()>=u32::MAX || f.callbacks@.len()==p.budget
        ||| count(&d,f.items@.len() as int)>p.budget
        ||| exists |i:u32,j:usize| #[trigger] z.rows.stale(&d,i,j) &&
             (f.callbacks@.contains_key((i,j)) || forall |k:TemplateId| k.0<p.code@.len() ==> !#[trigger] z.rows.at(p.slot(f,i,j)).names(p.types,k))
    }
    spec fn sealed<I:Interner>(self,z:Self,c:&[Summary],t:&TypeTable,xs:Seq<FramePlan>)->bool {
        let n=self.frames.items@.len();
        let limit=sharing::limited(sharing::quota(n,c@));
        exists |p:Policy,w:Transfer,left:nat| p.code==c && p.types==t &&
                p.roots==n && p.budget==limit && sharing::justified(c@,p.mask) &&
                #[trigger] self.issued::<I>(z,p,w,xs,left)
    }
    pub(super) closed spec fn terminal<I:Interner>(self,c:&[Summary],t:&TypeTable,r:Option<(Frames,Closure)>)->bool {
        r matches Some((f,plan)) && exists |z:Self| z.frames==f && #[trigger] self.completed::<I>(z,c,t,Some(plan))
    }
    closed spec fn completed<I:Interner>(self,z:Self,c:&[Summary],t:&TypeTable,out:Option<Closure>)->bool {
        let n=self.frames.items@.len();
        let limit=sharing::limited(sharing::quota(n,c@));
        match out {
            Some(Closure::Specialized(xs))=>self.sealed::<I>(z,c,t,xs@),
            Some(Closure::Guarded)=>exists |m:Seq<bool>| {
                let p=Policy{code:c,types:t,mask:m,roots:n,budget:limit};
                #[trigger] sharing::justified(c@,m) && p.fits(z.frames) && self.obstruction(z,p)
            },
            None=>false
        }
    }
}
type Site = (u32,usize,bool);
type Interface = (TemplateId,Seq<Option<crate::Ty>>);
impl Kernel {
    spec fn formal(self, owner:u32, reg:u32) -> Option<crate::Ty> {
        match self.rows.at(InstanceId(owner).at(reg)) {
            crate::index::Evidence::One(v) => Some(v.ty),
            _ => None,
        }
    }

    spec fn request(self,d:Dispatch,s:Site) -> Option<Interface> {
        let (i,j,indirect)=s;
        let b=d.summary(i as int);
        let a=if indirect {b.callbacks@[j as int]} else {b.calls@[j as int].inputs};
        let function=if indirect {self.rows.at(InstanceId(i).at(a.arguments@[0]))} else {crate::index::Evidence::Pending};
        if indirect && !(exists |k:TemplateId| k.0<d.code@.len() && #[trigger] function.names(d.types,k)) {
            None
        } else {
            let t=if indirect {choose |k:TemplateId| k.0<d.code@.len() && #[trigger] function.names(d.types,k)}
                else {b.calls@[j as int].callee};
            Some((t,Seq::new(d.code@[t.0 as int].parameters@.len(),|r:int|
                if r<a.arguments@.len() { self.formal(i,a.arguments@[r]) }
                else if a.spread.is_some() { None } else { Some(crate::Ty::VOID) })))
        }
    }

    spec fn issued_body(self,d:Dispatch,s:Site) -> Option<Interface> {
        let (i,j,indirect)=s;
        if indirect && !d.assigned(i,j) {None} else {
            let id=if indirect {d.frames.callbacks@[(i,j)]} else {d.frames.target(d.code@,i as int,j as int)};
            let b=d.summary(id.0 as int);
            Some((d.frames.items@[id.0 as int],b.parameters@.map_values(|r:u32|self.formal(id.0,r))))
        }
    }

    closed spec fn independent(self,code:&[Summary],types:&TypeTable,out:Option<Closure>) -> bool {
        let d=Dispatch { frames:&self.frames,code,types };
        let batch=crate::requests::Calls {
            sites:ISet::new(|s:Site| s.0<self.frames.items@.len() && s.1<
                if s.2 {d.summary(s.0 as int).callbacks@.len()} else {d.summary(s.0 as int).calls@.len()}),
            required:|s:Site|self.request(d,s),
            issued:|s:Site|self.issued_body(d,s),
            accepted:out matches Some(Closure::Specialized(_)),
        };
        d.ready() && batch.exact()
    }
}
}
