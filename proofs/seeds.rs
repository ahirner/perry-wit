use crate::slots::{Projection,height,stepped};
verus! {
spec fn selects(kind:Inventory,k:Key)->bool{kind==Inventory::Own || k.0!=Part::Data}

spec fn supplied(v:Seq<Projection>,t:Target,kind:Inventory,n:nat,k:Key)->bool {
    selects(kind,k) && exists|i:int|n<=i<v.len() && #[trigger] v[i].address==(t,Selector::Member(k.0,k.1))
}

spec fn inputs(v:Seq<Projection>,t:Target,kind:Inventory,n:nat,s:Set<Key>)->bool {
    forall|k:Key| #[trigger] s.contains(k)==supplied(v,t,kind,n,k)
}

impl<S:Keys> Descriptors<S> {
    pub(super) closed spec fn seeded<R:Rows>(self,col:Column<'_,R>,kind:Inventory,n:nat)->bool {
        let v=col.table.records();
        &&& self.valid()
        &&& inputs(v,col.target,kind,0,self.local.entries().to_set())
        &&& self.attempts.probes()<=n==height(v,col.target,v.len())
    }

    spec fn collecting<R:Rows>(self,col:Column<'_,R>,kind:Inventory,c:Cursor,n:nat)->bool {
        let v=col.table.records();
        &&& self.valid()
        &&& inputs(v,col.target,kind,c.limit(),self.local.entries().to_set())
        &&& crate::slots::valid(v) && c.follows(v,col.target)
        &&& self.attempts.probes()<=n && n+height(v,col.target,c.limit())==height(v,col.target,v.len())
    }

    proof fn first<R:Rows>(self,col:Column<'_,R>,kind:Inventory,c:Cursor)
        requires self.empty(),col.well_formed(),c.original(col.head),
        ensures self.collecting(col,kind,c,0),
    {
        col.opened(c);
        let v=col.table.records();
        assert forall|k:Key| !supplied(v,col.target,kind,c.limit(),k) by {
            if supplied(v,col.target,kind,c.limit(),k){
                let i=choose|i:int|c.limit()<=i<v.len() && v[i].address==(col.target,Selector::Member(k.0,k.1));
                assert(v[i].address.0==col.target);
            }
        }
    }

    proof fn scanned<R:Rows>(self,z:Self,col:Column<'_,R>,kind:Inventory,a:Cursor,b:Cursor,row:Projection,n:nat)
        requires n>0,self.collecting(col,kind,a,(n-1) as nat),
            b.ready(col.table.records()),stepped(a,b,col.table.records(),row),
            z.valid(),z.attempts.probes()<=self.attempts.probes()+1,
            z.local.entries().to_set()==match row.address.1{
                Selector::Member(p,k) if selects(kind,(p,k))=>self.local.entries().to_set().insert((p,k)),
                _=>self.local.entries().to_set(),
            },
        ensures z.collecting(col,kind,b,n),b.limit()<a.limit(),
    {
        let v=col.table.records();
        let t=col.target;
        a.advance(b,v,t,row);
        assert forall|k:Key| #[trigger] z.local.entries().to_set().contains(k)==supplied(v,t,kind,b.limit(),k) by {
            if supplied(v,t,kind,b.limit(),k){
                let i=choose|i:int|b.limit()<=i<v.len() && v[i].address==(t,Selector::Member(k.0,k.1));
                assert(v[i].address.0==t);
                if i>=a.limit(){assert(supplied(v,t,kind,a.limit(),k));}
            }
        }
    }
}

pub(super) struct SourceFacts {
    pub(super) allocated:bool,
    pub(super) invoke:bool,
    pub(super) classes:Seq<Key>,
}

pub(super) struct Sources {
    pub(super) objects:Seq<SourceFacts>,
    pub(super) rows:Seq<Projection>,
    pub(super) sets:walk::Universe,
    pub(super) ancestors:spec_fn(InstanceId,Provenance)->Path,
}

impl Sources {
    pub(super) open spec fn object(self,id:OriginId)->SourceFacts {self.objects[id.0 as int]}

    pub(super) closed spec fn describes<A,P,R:Rows>(self,id:OriginId,o:slots::Object<A,P>,table:&R)->bool {
        &&& self.rows==table.records()
        &&& self.object(id).allocated==(o.name is Alloc)
        &&& self.object(id).invoke==(o.name is Invoke)
        &&& (Column{table,target:Target::Named(id),head:o.slots}).well_formed()
    }

    spec fn selects(self,a:Address,k:Key)->bool {
        supplied(self.rows,Target::Named(a.0),a.1,0,k) ||
            a.1==Inventory::Accessors && self.object(a.0).includes(k)
    }

    spec fn visits(self,a:Address)->nat {
        height(self.rows,Target::Named(a.0),self.rows.len())+
            if a.1==Inventory::Accessors {self.object(a.0).classes.len()}else{0nat}
    }
}

impl SourceFacts {
    spec fn includes(self,k:Key)->bool {k.0!=Part::Data && self.classes.contains(k)}

    pub(super) closed spec fn with_classes<S:Keys>(self,a:Descriptors<S>,b:Descriptors<S>)->bool {
        &&& b.valid() && b.attempts.probes()<=a.attempts.probes()+self.classes.len()
        &&& forall|k:Key| #[trigger] b.local.entries().to_set().contains(k)==(self.includes(k) || a.local.entries().to_set().contains(k))
    }

    spec fn demand(self,d:Delivery)->bool {!self.allocated || d!=Delivery::Never}
}

impl<S:Keys> Inventories<S>{
    pub(super) closed spec fn room(self)->bool{self.rows@.len()<=u32::MAX}
}

pub(super) trait CatalogModel:Tables {
    spec fn graph(&self)->Inventories<Self::Fields>;
    spec fn subscriptions(&self)->Subscriptions<Self::List,Memory<Self>>;
    spec fn worklist(&self)->Pending<Self::Bitmap>;
    spec fn sources(&self)->Sources;
}
pub(super) closed spec fn state<H:CatalogModel>(caller:&H)->(Inventories<H::Fields>,Subscriptions<H::List,Memory<H>>,Pending<H::Bitmap>,Sources){
        (caller.graph(),caller.subscriptions(),caller.worklist(),caller.sources())
    }

pub(super) closed spec fn access<H:CatalogModel>(caller:&H)->bool {caller.graph().established() && caller.subscriptions().ready() && caller.worklist().ready()}

pub(super) closed spec fn shared<H:CatalogModel>(caller:&H,z:&H,id:OriginId)->bool {
        let r=caller.subscriptions();
        let s=z.subscriptions();
        &&& z.graph()==caller.graph() && z.sources()==caller.sources()
        &&& (s==r && z.worklist()==caller.worklist()) ||
            exists|owner:InstanceId|marked(r,s,caller.worklist(),z.worklist(),Fact::Effects(owner))
    }

pub(super) closed spec fn requested<H:CatalogModel>(caller:&H,z:&H,a:Address,id:InventoryId)->bool {
        let g=caller.graph();
        let h=z.graph();
        let object=caller.sources().object(a.0);
        let x=caller.subscriptions();
        let y=z.subscriptions();
        let d=x.dependency(Fact::Origin(a.0)).delivery;
        &&& access(z) && z.sources()==caller.sources()
        &&& x.preserves(y)
        &&& h.has(id) && h.located(a,Some(id)) && h@.total().inspections==g@.total().inspections
        &&& if find(g@.index,a).is_some(){state(caller)==state(z)}else{
            &&& h.problem@==g.problem@.with_origin(a,h.local(id).to_set())
            &&& h@.rows.drop_last()==g@.rows && h@.rows.len()==g@.rows.len()+1
            &&& h.connected@==g.connected@ && h.pops==g.pops
            &&& h@.total().pairs==g@.total().pairs
            &&& 0<=h@.total().probes-g@.total().probes<=caller.sources().visits(a)
            &&& forall|k:Key| #[trigger] h.local(id).to_set().contains(k)==caller.sources().selects(a,k)
            &&& object.demand(d) && x.watches(Fact::Origin(a.0)) ==> y.memo().vacant()
            &&& object.demand(d) ==> x.dependency(Fact::Origin(a.0)).readers.to_set().subset_of(
                    z.worklist().notices().skip(caller.worklist().notices().len() as int).to_set())
        }
    }

proof fn issue<H:CatalogModel>(x:&H,a:&H,b:&H,id:OriginId)
    requires access(x),shared(x,a,id),marked(a.subscriptions(),b.subscriptions(),a.worklist(),b.worklist(),Fact::Origin(id)),
    ensures ({
        let r=x.subscriptions();
        let s=b.subscriptions();
        &&& r.preserves(s)
        &&& r.watches(Fact::Origin(id)) ==> s.memo().vacant()
        &&& r.dependency(Fact::Origin(id)).readers.to_set().subset_of(
            b.worklist().notices().skip(x.worklist().notices().len() as int).to_set())
    }),
{
    let f=Fact::Origin(id);
    let r=x.subscriptions();
    let v=b.worklist().notices();
    let n=x.worklist().notices().len() as int;
    let m=a.worklist().notices().len() as int;
    let list=r.dependency(f).readers;
    let notices=v.skip(n);
    assert forall|reader:Reader|list.to_set().contains(reader) implies notices.to_set().contains(reader) by {
        let i=list.index_of(reader);
        assert(notices[i+m-n]==reader);
    }
}
}
