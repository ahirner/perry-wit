verus! {
pub(super) trait RowModel:Sized {
    spec fn records(&self)->Seq<Projection>;
}

impl Target {
    pub(super) closed spec fn source(self)->Fact {
        match self {Target::Named(id)=>Fact::Origin(id),Target::Residual(owner)=>Fact::Effects(owner)}
    }
}

pub(super) open spec fn count(head:Option<ProjectionId>)->nat {
    if let Some(id)=head {id.0 as nat + 1}else {0}
}
pub(super) open spec fn mask(k:Selector)->u8 {
    match k {
        Selector::Member(p,_) | Selector::Own(p,_)=>match p {
            Part::Data=>1,Part::Getter=>2,Part::Setter=>4,
        },
        Selector::Absent(Property::Field(_))=>9,
        Selector::Absent(_)=>1,
        _=>0,
    }
}

pub(super) open spec fn fixed(k:Selector)->bool {
    named(k) || matches!(k,Selector::Absent(Property::Field(_)))
}

pub(super) open spec fn indirect(k:Selector)->bool {
    matches!(k,Selector::Member(..)|Selector::Own(..)|Selector::Absent(_)) && !fixed(k)
}

pub(super) open spec fn found(v:Seq<Projection>,t:Target,k:Selector,id:Option<ProjectionId>)->bool {
    &&& count(id)<=v.len()
    &&& forall|i:int| 0<=i<v.len() ==> (#[trigger] v[i].address==(t,k) <==> count(id)==i+1)
}

pub(super) open spec fn eligible(p:Projection,t:Target,sparse:bool)->bool{
    p.address.0==t && (!sparse || indirect(p.address.1))
}

pub(super) open spec fn last(v:Seq<Projection>,t:Target,sparse:bool,head:Option<ProjectionId>,n:nat)->bool{
    &&& count(head)<=n<=v.len()
    &&& head.is_some() ==> eligible(v[count(head)-1],t,sparse)
    &&& forall|i:int|0<=i<n && eligible(#[trigger] v[i],t,sparse) ==> i<count(head)
}

pub(super) open spec fn contains_mask(v:Seq<Projection>,t:Target,n:nat,parts:u8)->bool {
    forall|i:int|0<=i<n && #[trigger] v[i].address.0==t && mask(v[i].address.1)!=0 ==> parts & mask(v[i].address.1)==mask(v[i].address.1)
}

spec fn linked_at(v:Seq<Projection>,i:int)->bool {
    let p=v[i];
    &&& last(v,p.address.0,false,p.next,i as nat)
    &&& last(v,p.address.0,true,p.indirect,i as nat)
    &&& contains_mask(v,p.address.0,(i+1) as nat,p.parts)
    &&& forall|j:int|0<=j<i ==> #[trigger] v[j].address!=p.address
}

pub(super) closed spec fn valid(v:Seq<Projection>)->bool {
    &&& v.len()<=usize::MAX
    &&& forall|i:int|0<=i<v.len() ==> #[trigger] linked_at(v,i)
}

proof fn previous(v:Seq<Projection>,t:Target,head:Option<ProjectionId>)
    requires valid(v),last(v,t,false,head,v.len()),
    ensures head.is_some() ==> last(v,t,true,if indirect(v[count(head)-1].address.1){head}else{v[count(head)-1].indirect},v.len()),
        head.is_some() ==> contains_mask(v,t,v.len(),v[count(head)-1].parts),
        head.is_none() ==> contains_mask(v,t,v.len(),0),
{
    if head.is_some() {
        let a=count(head)-1;
        let item=v[a];
        assert(linked_at(v,a));
        let m=if indirect(item.address.1){head}else{item.indirect};
        assert forall|i:int|0<=i<v.len() && eligible(#[trigger] v[i],t,true) implies i<count(m) by {
            if i<a {assert(i<count(item.indirect));}
        }
        assert forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==t && mask(v[i].address.1)!=0
            implies item.parts & mask(v[i].address.1)==mask(v[i].address.1) by {assert(i<=a);}
    }
}

proof fn more(a:u8,b:u8,c:u8)
    requires a==c || b&c==c,
    ensures (a|b)&c==c,
{assert((a|b)&c==c) by(bit_vector) requires a==c || b&c==c;}

proof fn linked(v:Seq<Projection>,x:Projection,prior:u8)
    requires valid(v),last(v,x.address.0,false,x.next,v.len()),found(v,x.address.0,x.address.1,None),
        v.len()<usize::MAX,
        x.parts==mask(x.address.1)|prior,
        x.next.is_none() ==> prior==0 && x.indirect.is_none(),
        x.next.is_some() ==> {
            let item=v[count(x.next)-1];
            prior==item.parts && x.indirect==if indirect(item.address.1){x.next}else{item.indirect}
        },
    ensures valid(v.push(x)),
{
    previous(v,x.address.0,x.next);
    let z=v.push(x);
    let t=x.address.0;
    assert(last(z,t,false,x.next,v.len()));
    assert forall|i:int|0<=i<z.len() && #[trigger] z[i].address.0==t && mask(z[i].address.1)!=0
         implies x.parts & mask(z[i].address.1)==mask(z[i].address.1) by {
        if i<v.len(){assert(z[i]==v[i]);}
        more(mask(x.address.1),prior,mask(z[i].address.1));
    }
    assert forall|i:int|0<=i<z.len() implies #[trigger] linked_at(z,i) by {
        if i<v.len(){assert(z[i]==v[i]);assert(linked_at(v,i));}
    }
}

impl Cursor {
    pub(super) closed spec fn original(self,head:Option<ProjectionId>)->bool {
        self==Cursor{rest:head,exact:None,earlier:None,sparse:false}
    }

    pub(super) closed spec fn limit(self)->nat{
        if count(self.exact)>count(self.rest){count(self.exact)}else{count(self.rest)}
    }

    spec fn outstanding(self)->nat {
        if self.earlier.is_some(){2}else if self.exact.is_some(){1}else{0}
    }

    pub(super) closed spec fn ready(self,v:Seq<Projection>)->bool{
        &&& self.limit()<=v.len()
        &&& self.earlier.is_some() ==> count(self.earlier)<count(self.exact) && !indirect(v[count(self.earlier)-1].address.1)
        &&& self.rest.is_some() ==> !self.sparse || indirect(v[count(self.rest)-1].address.1)
        &&& self.rest.is_some() && self.exact.is_some() ==> self.sparse && !indirect(v[count(self.exact)-1].address.1)
    }

    pub(super) closed spec fn has(self,v:Seq<Projection>,i:int)->bool{
        0<=i<v.len() && i<self.limit() && (i+1==count(self.exact) || i+1==count(self.earlier) || (i<count(self.rest) && eligible(v[i],v[count(self.rest)-1].address.0,self.sparse)))
    }
}

pub(super) closed spec fn stepped(a:Cursor,b:Cursor,v:Seq<Projection>,row:Projection)->bool{
    let j=a.limit()-1;
    &&& b.limit()<a.limit()
    &&& row==v[j]
    &&& a.has(v,j)
    &&& a.rest.is_none() ==> b.rest.is_none() && b.exact==a.earlier && b.earlier.is_none()
    &&& forall|i:int| #[trigger] b.has(v,i) <==> a.has(v,i) && i<j
}

proof fn matching_part(q:Selector,k:Selector,parts:u8)
    requires matches!(q,Selector::Member(..)|Selector::Own(..)),relevant(q,k),parts&mask(k)==mask(k),
    ensures parts&mask(q)!=0,
{if mask(k)==9 {assert(parts&1u8!=0u8) by(bit_vector) requires parts&9u8==9u8;}}

spec fn relevant(q:Selector,k:Selector)->bool {
    use Selector::{Member,Own,Absent,Enumerated};
    q==k || match (q,k) {
        (Member(p,Property::Field(n))|Own(p,Property::Field(n)),Member(s,Property::Field(m)))=>p==s && n==m,
        (Member(p,_)|Own(p,_),Member(s,_))=>p==s,
        (Member(Part::Data,Property::Field(n)),Absent(Property::Field(m)))=>n==m,
        (Member(Part::Data,Property::Field(_)),Absent(_))|(Absent(_),Member(Part::Data,Property::Field(_)))=>true,
        (Enumerated(..),Member(..))=>true,
        _=>false,
    }
}

pub(super) open spec fn named(k:Selector)->bool {
    matches!(k,Selector::Member(_,Property::Field(_)))
}

impl<S:Rows> Column<'_,S> {
    pub(super) closed spec fn well_formed(&self)->bool {
        let v=self.table.records();
        valid(v) && last(v,self.target,false,self.head,v.len())
    }

    proof fn skipped(&self,q:Selector)
        requires self.well_formed(),self.head.is_some() ==> {
            &&& matches!(q,Selector::Member(..)|Selector::Own(..))
            &&& self.table.records()[count(self.head)-1].parts & mask(q)==0
        },
        ensures self.complete(q,Cursor{rest:None,exact:None,earlier:None,sparse:false}),
    {
        reveal(Column::complete);
        let v=self.table.records();
        previous(v,self.target,self.head);
        assert forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==self.target
            implies !relevant(q,v[i].address.1) by {
            if relevant(q,v[i].address.1) {
                matching_part(q,v[i].address.1,v[count(self.head)-1].parts);
            }
        }
    }

    proof fn full(&self,q:Selector)
        requires self.well_formed(),
        ensures self.complete(q,Cursor{rest:self.head,exact:None,earlier:None,sparse:false}),
    {
        reveal(Column::complete);
    }

    proof fn hit(&self,id:ProjectionId,key:Selector,exact:Option<ProjectionId>)
        requires self.well_formed(),self.head==Some(id),{
            let v=self.table.records();
            let h=v[id.0 as int];
            if h.address.1==key {exact==Some(id)}
            else if h.next.is_some() {found(v,self.target,key,exact)}
            else {exact==None}
        },
        ensures found(self.table.records(),self.target,key,exact),
    {
        let v=self.table.records();
        assert(linked_at(v,id.0 as int));
    }

    proof fn indexed(&self,id:ProjectionId,query:Selector,key:Selector,data:Option<ProjectionId>,removed:Option<ProjectionId>,c:Cursor)
        requires self.well_formed(),self.head==Some(id),found(self.table.records(),self.target,key,data),
            contains_mask(self.table.records(),self.target,self.table.records().len(),self.table.records()[id.0 as int].parts),
            if let Selector::Member(Part::Data,n @ Property::Field(_))=query {
                if self.table.records()[id.0 as int].parts&8!=0 {found(self.table.records(),self.target,Selector::Absent(n),removed)}
                else {removed.is_none()}
            } else {removed.is_none()},
            (c.exact==data && c.earlier==removed || c.exact==removed && c.earlier==data),
            c.earlier.is_some() ==> count(c.earlier)<=count(c.exact),
            if c.sparse {
                &&& last(self.table.records(),self.target,true,c.rest,self.table.records().len())
                &&& matches!(query,Selector::Member(_,Property::Field(_))|Selector::Own(_,Property::Field(_)))
                &&& named(key)
                &&& forall|k:Selector| #[trigger] relevant(query,k) && !indirect(k) ==> key==k || k is Absent
            } else {
                &&& c.rest.is_none()
                &&& key==query && !named(query)
                &&& forall|k:Selector| #[trigger] relevant(query,k) ==> key==k
            },
        ensures c.ready(self.table.records()),self.complete(query,c),
            self.direct(query) ==> c.rest.is_none() && c.outstanding()<=self.lookups(query),
    {
        reveal(Column::complete);
        let v=self.table.records();
        let m=v[id.0 as int].parts;
        if let Selector::Member(Part::Data,n @ Property::Field(_))=query {
            if m&8==0 {
                assert(m&9u8!=9u8) by(bit_vector) requires m&8u8==0u8;
                assert forall|i:int|0<=i<v.len() implies #[trigger] v[i].address!=(self.target,Selector::Absent(n))
                    by { if v[i].address==(self.target,Selector::Absent(n)) {
                        assert(v[i].address.0==self.target);
                    } }
            }
        }
        if removed.is_some() {
            let i=count(removed)-1;
            if data==removed {assert(v[i].address.1==key);}
        }
        if self.direct(query) && c.rest.is_some(){assert(!fixed(v[count(c.rest)-1].address.1));}
        assert forall|i:int|0<=i<v.len() implies {
            let p=#[trigger] v[i];
            &&& c.has(v,i) ==> p.address.0==self.target
            &&& p.address.0==self.target && (relevant(query,p.address.1)
                || (named(query) && c.limit()>0 && indirect(p.address.1))) ==> c.has(v,i)
        } by {
            if v[i].address.0==self.target && relevant(query,v[i].address.1) && !indirect(v[i].address.1) && v[i].address.1!=key {
                assert(v[i].address.1 is Absent);
            if data==removed {assert(v[i].address.1==key);}
            }
        }
    }

    #[verifier::opaque]
    pub(super) closed spec fn complete(&self,q:Selector,c:Cursor)->bool {
        let v=self.table.records();
        forall|i:int|0<=i<v.len() ==> {
            let p=#[trigger] v[i];
            &&& c.has(v,i) ==> p.address.0==self.target
            &&& p.address.0==self.target && (relevant(q,p.address.1)
                || (named(q) && c.limit()>0 && indirect(p.address.1))) ==> c.has(v,i)
        }
    }

    pub(super) closed spec fn typed<T:RecordModel>(&self,t:&T,values:Seq<Value>)->bool {
        let v=self.table.records();
        forall|i:int| 0<=i<v.len() ==> {
            let slot=#[trigger] v[i].slot.0;
            slot<values.len() && t.valid(values[slot as int].ty)
        }
    }

    pub(super) closed spec fn direct(&self,k:Selector)->bool {
        let v=self.table.records();
        named(k) && forall|i:int| 0<=i<v.len() && #[trigger] v[i].address.0==self.target ==> fixed(v[i].address.1)
    }

    pub(super) closed spec fn lookups(&self,q:Selector)->nat {
        match q {
            Selector::Member(Part::Data,k) if self.present(Selector::Absent(k))=>2,
            _=>1,
        }
    }

    spec fn scanned(&self,q:Selector,c:Cursor,n:usize)->bool {
        crate::coverage::costed() && self.direct(q) ==> c.rest.is_none() && n+c.outstanding()<=self.lookups(q)
    }
}
}

verus! {
spec fn reading_slot<L:Readers,C>(s:Subscriptions<L,C>,f:Fact,reader:InstanceId)->bool {
    s.dependency(f).readers.to_set().contains(current(s.site(),reader))
}

spec fn before_end(c:Option<Cursor>,v:Seq<Projection>,i:int)->bool{c.is_some() && c.unwrap().has(v,i)}

proof fn covered<T:Names>(t:&T,q:Selector,k:Selector)
    requires matches_slot(t,q,k),
    ensures relevant(q,k),
{}

impl<S:Rows> Column<'_,S> {
    pub(super) closed spec fn gathered<T:RecordModel,L:Readers,C>(&self,initial:&T,
        a:Subscriptions<L,C>,b:Subscriptions<L,C>,values:Seq<Value>,reader:InstanceId,q:Selector,
        c:Option<Cursor>,t:&T,layout:Ty)->bool {
        let v=self.table.records();
        &&& a.retains(b) && a.memo()==b.memo()
        &&& reading_slot(b,self.target.source(),reader)
        &&& forall|i:int| 0<=i<v.len() && !before_end(c,v,i) && #[trigger] v[i].address.0==self.target
            && matches_slot(initial,q,v[i].address.1) ==> {
                let slot=v[i].slot;
                &&& reading_slot(b,Fact::Storage(slot),reader)
                &&& included(t,values[slot.0 as int].ty,layout)
        }
    }

    proof fn begin<T:Storage+Names,L:Readers,C>(&self,t:&T,a:Subscriptions<L,C>,b:Subscriptions<L,C>,
        values:Seq<Value>,reader:InstanceId,q:Selector,c:Cursor,layout:Ty)
        requires added(a,b,self.target.source(),reader,false),self.complete(q,c),
        ensures self.gathered(t,a,b,values,reader,q,Some(c),t,layout),
    {
        reveal(Column::complete);
        let v=self.table.records();
        assert forall|i:int| 0<=i<v.len() && #[trigger] v[i].address.0==self.target && matches_slot(t,q,v[i].address.1)
            implies c.has(v,i) by {covered(t,q,v[i].address.1);}
    }

    proof fn finish<T:RecordModel,L:Readers,C>(&self,initial:&T,a:Subscriptions<L,C>,b:Subscriptions<L,C>,
        values:Seq<Value>,reader:InstanceId,q:Selector,c:Cursor,t:&T,layout:Ty)
        requires self.gathered(initial,a,b,values,reader,q,Some(c),t,layout),c.limit()==0,
        ensures self.gathered(initial,a,b,values,reader,q,None,t,layout),
    {}

    proof fn advance<T:Storage+Names,L:Readers,C>(&self,initial:&T,a:Subscriptions<L,C>,values:Seq<Value>,
        reader:InstanceId,q:Selector,c:Cursor,t:&T,x:Subscriptions<L,C>,layout:Ty,
        d:Cursor,z:&T,y:Subscriptions<L,C>,out:Ty,p:Projection)
        requires self.typed(t,values),t.valid(layout),self.gathered(initial,a,x,values,reader,q,Some(c),t,layout),
            stepped(c,d,self.table.records(),p),c.ready(self.table.records()),extends(initial,t),extends(t,z),included(z,layout,out),
            if matches_slot(t,q,p.address.1) {
                added(x,y,Fact::Storage(p.slot),reader,false) && included(z,values[p.slot.0 as int].ty,out)
            }else{x==y},
        ensures self.gathered(initial,a,y,values,reader,q,Some(d),z,out),
    {
        let v=self.table.records();
        assert forall|f:Fact| reading_slot(x,f,reader) implies #[trigger] reading_slot(y,f,reader) by {
            if f!=Fact::Storage(p.slot) {assert(y.dependency(f)==x.dependency(f));}
        }
        assert forall|i:int|0<=i<v.len() && !before_end(Some(d),v,i) && #[trigger] v[i].address.0==self.target
            && matches_slot(initial,q,v[i].address.1) implies {
                let slot=v[i].slot;
                &&& reading_slot(y,Fact::Storage(slot),reader)
                &&& included(z,values[slot.0 as int].ty,out)
        } by {}
    }
}
}

verus! {
spec fn conflict<T:Names>(t:&T,key:Selector,k:Property)->bool {
    key!=Selector::Member(Part::Data,k) && match key {
        Selector::Member(_,p) | Selector::Absent(p)=>crate::property::intersects(t,k,p),
        Selector::Prototype | Selector::Integrity=>true,
        _=>false,
    }
}

spec fn clear<T:Names>(t:&T,v:Seq<Projection>,base:Target,k:Property)->bool {
    forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==base ==> !conflict(t,v[i].address.1,k)
}

spec fn field(v:Seq<Projection>,base:Target,k:Property,i:int)->bool {
    0<=i<v.len() && v[i].address==(base,Selector::Member(Part::Data,k))
}

pub(super) closed spec fn unique_data<T:Names>(t:&T,v:Seq<Projection>,base:Target,k:Property)->Option<LocId> {
    if clear(t,v,base,k) && exists|i:int| field(v,base,k,i) {
        let i=choose|i:int| field(v,base,k,i);
        Some(v[i].slot)
    }else{None}
}

impl<A,P> Object<A,P> {
    pub(super) closed spec fn unique<T:Names>(&self,t:&T,v:Seq<Projection>,base:OriginId,k:Property,
        d:Delivery,e:Execution,class:bool)->Option<LocId> {
        if self.name is Alloc && !(self.visibility is Exposed) && !class
            && (d==Delivery::Never || d==Delivery::Queued && e==Execution::Initial) {
            unique_data(t,v,Target::Named(base),k)
        }else{None}
    }
}

impl<S:Rows> Column<'_,S> {
    proof fn start<T:Names>(&self,t:&T,k:Property,c:Cursor)
        requires self.well_formed(),k is Field,self.complete(Selector::Member(Part::Data,k),c),
            c.limit()>0,!self.present(Selector::Prototype),!self.present(Selector::Integrity),
            !self.present(Selector::Member(Part::Getter,k)),!self.present(Selector::Member(Part::Setter,k)),
        ensures self.examined(t,k,c,None),
    {
        reveal(Column::complete);
        let v=self.table.records();
        let q=Selector::Member(Part::Data,k);
        assert forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==self.target && !c.has(v,i)
            implies !conflict(t,v[i].address.1,k) && !field(v,self.target,k,i) by {
            let f=v[i].address.1;
            assert(!indirect(f));
            assert(!relevant(q,f));
        }
    }

    proof fn denied<T:Names>(&self,t:&T,k:Property,c:Cursor)
        requires k is Field,self.complete(Selector::Member(Part::Data,k),c),
            c.limit()==0 || self.present(Selector::Prototype) || self.present(Selector::Integrity)
            || self.present(Selector::Member(Part::Getter,k)) || self.present(Selector::Member(Part::Setter,k)),
        ensures unique_data(t,self.table.records(),self.target,k)==None,
    {
        reveal(Column::complete);
        let v=self.table.records();
        if c.limit()==0 {
            assert forall|i:int| !field(v,self.target,k,i) by {
                if field(v,self.target,k,i){assert(v[i].address.0==self.target);assert(c.has(v,i));}
            }
        }else{
        }
    }

    spec fn present(&self,k:Selector)->bool {
        let v=self.table.records();
        exists|i:int|0<=i<v.len() && v[i].address==(self.target,k)
    }

    proof fn selected<T:Names>(&self,t:&T,k:Property,c:Cursor,slot:Option<LocId>)
        requires self.examined(t,k,c,slot),c.limit()==0,
        ensures slot==unique_data(t,self.table.records(),self.target,k),
    {
        let v=self.table.records();
        if exists|i:int| field(v,self.target,k,i) {
            let i=choose|i:int| field(v,self.target,k,i);
            assert(!c.has(v,i));
        }
    }

    proof fn blocked<T:Names>(&self,t:&T,k:Property,c:Cursor,d:Cursor,p:Projection)
        requires stepped(c,d,self.table.records(),p),conflict(t,p.address.1,k),
            forall|i:int|c.has(self.table.records(),i) ==> self.table.records()[i].address.0==self.target,
        ensures unique_data(t,self.table.records(),self.target,k).is_none(),
    {
        let v=self.table.records();
        assert(!clear(t,v,self.target,k));
    }

    proof fn checked<T:Names>(&self,t:&T,k:Property,c:Cursor,d:Cursor,p:Projection,a:Option<LocId>,b:Option<LocId>)
        requires self.well_formed(),self.examined(t,k,c,a),c.ready(self.table.records()),stepped(c,d,self.table.records(),p),!conflict(t,p.address.1,k),
            b==if p.address.1==Selector::Member(Part::Data,k){Some(p.slot)}else{a},
        ensures self.examined(t,k,d,b),
    {
        let v=self.table.records();
        let j=c.limit()-1;
        assert forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==self.target && !d.has(v,i)
            implies !conflict(t,v[i].address.1,k) && (field(v,self.target,k,i) ==> b==Some(v[i].slot)) by {
            if i!=j {
                assert(!c.has(v,i));
                if field(v,self.target,k,i) {
                    if i<j {assert(linked_at(v,j));}else{assert(linked_at(v,i));}
                }
            }
        }
        if b.is_some() && a!=b {assert(field(v,self.target,k,j));}
    }

    spec fn examined<T:Names>(&self,t:&T,k:Property,c:Cursor,slot:Option<LocId>)->bool {
        let v=self.table.records();
        &&& forall|i:int|c.has(v,i) ==> v[i].address.0==self.target
        &&& forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==self.target && !c.has(v,i)
            ==> !conflict(t,v[i].address.1,k) && (field(v,self.target,k,i) ==> slot==Some(v[i].slot))
        &&& slot.is_some() ==> exists|i:int|field(v,self.target,k,i) && slot==Some(v[i].slot)
    }
}
}

verus! {
pub(super) closed spec fn property_of(k:Selector)->Option<Property>{
    match k {
        Selector::Member(_,p)|Selector::Own(_,p)|Selector::Enumerated(_,p)=>Some(p),
        _=>None,
    }
}

pub(super) closed spec fn obscured(k:Selector,v:Value)->Value{
    match property_of(k) {
        Some(Property::Any|Property::Index|Property::Symbol(None)|Property::Argument(_))=>
            Value{ty:v.ty,origin:Provenance::Open(crate::Members::Empty)},
        _=>v,
    }
}

impl<S:Rows,T:Names> Selection<'_,S,T> {
    spec fn rows(&self)->Seq<Projection>{self.column.table.records()}

    pub(super) closed spec fn valid(&self)->bool {
        self.column.well_formed() && forall|i:int|0<=i<self.rows().len() ==> #[trigger] self.rows()[i].slot.0<self.values@.len()
    }

    pub(super) closed spec fn selects(&self,i:int)->bool{
        let p=self.rows()[i];
        &&& 0<=i<self.rows().len() && p.address.0==self.column.target
        &&& matches_slot(self.types,self.key,p.address.1) ||
            matches!((self.key,p.address.1),(Selector::Enumerated(..),Selector::Member(..)))
    }

    spec fn answer(&self,i:int)->(Selector,Value) {
        let p=self.rows()[i];
        let value=self.values@[p.slot.0 as int];
        let request=match (self.key,p.address.1){
            (Selector::Enumerated(..),Selector::Member(part,k))=>Selector::Enumerated(part,k),
            _=>self.key,
        };
        let result=if self.column.target is Named {value}else{obscured(request,value)};
        if matches!((self.key,p.address.1),(Selector::Enumerated(..),Selector::Member(..))) {
            (request,result)
        }else{(p.address.1,result)}
    }

    pub(super) closed spec fn remaining(&self,c:Cursor)->bool {
        let v=self.rows();
        &&& c.ready(v)
        &&& forall|i:int| #[trigger] c.has(v,i) ==> v[i].address.0==self.column.target
        &&& forall|i:int| i<c.limit() && #[trigger] self.selects(i) ==> c.has(v,i)
    }

    pub(super) closed spec fn emitted<L:Readers,C>(&self,a:Cursor,b:Cursor,
        x:Subscriptions<L,C>,y:Subscriptions<L,C>,out:Option<(Selector,Value)>)->bool {
        if let Some(pair)=out {
            exists|i:int|b.limit()<=i<a.limit() && self.selects(i) && pair==self.answer(i)
                && (forall|j:int|b.limit()<=j<a.limit() && #[trigger] self.selects(j) ==> j==i)
                && added(x,y,Fact::Storage(self.rows()[i].slot),self.reader,true)
        }else{
            &&& b.limit()==0 && x==y
            &&& forall|i:int|i<a.limit() ==> !self.selects(i)
        }
    }

    proof fn started(&self,c:Cursor)
        requires c.ready(self.rows()),self.column.complete(self.key,c),
        ensures self.remaining(c),forall|i:int|self.selects(i) ==> i<c.limit(),
    {
        reveal(Column::complete);
        let v=self.rows();
        assert forall|i:int|self.selects(i) implies c.has(v,i) by {
            let k=v[i].address.1;
            if matches_slot(self.types,self.key,k){covered(self.types,self.key,k);}
        }
    }

    proof fn examined(&self,a:Cursor,b:Cursor,p:Projection)
        requires self.remaining(a),stepped(a,b,self.rows(),p),b.ready(self.rows()),
        ensures self.remaining(b),p.address.0==self.column.target,
            forall|j:int| b.limit()<=j<a.limit() && #[trigger] self.selects(j) ==> j==a.limit()-1,
    {
        let v=self.rows();
        assert forall|j:int| b.limit()<=j<a.limit() && #[trigger] self.selects(j) implies j==a.limit()-1 by {
            if j<a.limit()-1 {assert(a.has(v,j));assert(b.has(v,j));}
        }
    }

    proof fn yielded<L:Readers,C>(&self,start:Cursor,a:Cursor,b:Cursor,p:Projection,x:Subscriptions<L,C>,y:Subscriptions<L,C>,pair:(Selector,Value))
        requires stepped(a,b,self.rows(),p),a.limit()<=start.limit(),
            self.selects(a.limit()-1),pair==self.answer(a.limit()-1),
            forall|j:int| a.limit()<=j<start.limit() ==> !self.selects(j),
            forall|j:int| b.limit()<=j<a.limit() && #[trigger] self.selects(j) ==> j==a.limit()-1,
            added(x,y,Fact::Storage(p.slot),self.reader,true),
        ensures self.emitted(start,b,x,y,Some(pair)),
    {}
}
}

verus! {
pub(super) open spec fn height(v:Seq<Projection>,t:Target,n:nat)->nat
    decreases n,
{
    if n==0{0}
    else{height(v,t,(n-1) as nat)+if v[n-1].address.0==t {1nat}else{0nat}}
}

pub(super) proof fn empty_span(v:Seq<Projection>,t:Target,n:nat,m:nat)
    requires n<=m<=v.len(),forall|i:int|n<=i<m ==> #[trigger] v[i].address.0!=t,
    ensures height(v,t,n)==height(v,t,m),
    decreases m,
{
    if n<m {empty_span(v,t,n,(m-1) as nat);}
}

impl Cursor {
    pub(super) closed spec fn entry_at(self,after:Cursor,v:Seq<Projection>,out:Option<(Selector,LocId)>)->bool {
        let p=v[self.limit()-1];
        &&& out.is_some()==(self.limit()>0)
        &&& out.is_none() ==> self==after
        &&& out.is_some() ==> stepped(self,after,v,p) && out==Some((p.address.1,p.slot))
    }

    pub(super) open spec fn follows(self,v:Seq<Projection>,t:Target)->bool {
        self.ready(v) && forall|i:int|#[trigger] self.has(v,i) <==> (0<=i<self.limit() && v[i].address.0==t)
    }

    pub(super) proof fn advance(self,b:Cursor,v:Seq<Projection>,t:Target,p:Projection)
        requires self.follows(v,t),b.ready(v),stepped(self,b,v,p),
        ensures b.follows(v,t),p==v[self.limit()-1],p.address.0==t,
            0<self.limit()<=v.len(),b.limit()<self.limit(),
            height(v,t,b.limit())+1==height(v,t,self.limit()),
            forall|i:int|b.limit()<=i<self.limit()-1 ==> #[trigger] v[i].address.0!=t,
    {
        let top=self.limit()-1;
        assert forall|i:int|b.limit()<=i<top implies #[trigger] v[i].address.0!=t by {
            if v[i].address.0==t {assert(self.has(v,i));assert(b.has(v,i));}
        }
        empty_span(v,t,b.limit(),top as nat);
    }
}

impl<S:Rows> Column<'_,S> {
    pub(super) proof fn opened(&self,c:Cursor)
        requires self.well_formed(),c.original(self.head),
        ensures ({
            let v=self.table.records();
            &&& valid(v)
            &&& c.follows(v,self.target)
            &&& c.limit()<=v.len()
            &&& forall|i:int|c.limit()<=i<v.len() ==> #[trigger] v[i].address.0!=self.target
            &&& height(v,self.target,c.limit())==height(v,self.target,v.len())
        })
    {
        let v=self.table.records();
        empty_span(v,self.target,c.limit(),v.len());
    }
}
}
