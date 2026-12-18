verus! {
impl crate::laws::Order<()> for Interest {
    open(crate) spec fn le(self,c:(),b:Self)->bool {
        self==Self::Idle || self==b || b==Self::Ready
    }
    open(crate) spec fn level(self,_:())->nat {match self {Self::Idle=>0,Self::Waiting=>1,Self::Ready=>2}}
    proof fn ordered(self,c:(),b:Self,d:Self) {}
}

pub(super) open spec fn changed_interest<A,P,L:Readers,C:Cache,B:Marks>(o:Object<A,P>,n:Object<A,P>,id:OriginId,q:CallProbe,d:Interest,
    a:Subscriptions<L,C>,b:Subscriptions<L,C>,p:Pending<B>,r:Pending<B>,out:Interest)->bool {
    let i=if q==CallProbe::Known {0int}else{1int};
    let prior=o.calls@[i];
    &&& n.calls@==o.calls@.update(i,out)
    &&& n.name==o.name && n.slots==o.slots && n.visibility==o.visibility
    &&& crate::laws::advanced((),prior,d,out,prior!=out)
    &&& if prior!=out {crate::subscriptions::marked(a,b,p,r,Fact::Origin(id))}else{p==r && a==b}
}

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

    pub(super) closed spec fn pending(self,v:Seq<Projection>)->Set<int> {
        Set::range(0,v.len() as int).filter(|i:int|self.has(v,i))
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
    &&& forall|i:int| #[trigger] a.has(v,i) ==> i==j || i<b.limit()
    &&& forall|i:int| #[trigger] b.has(v,i) <==> a.has(v,i) && i<j
    &&& a.pending(v) =~= b.pending(v).insert(j)
}

proof fn matching_part(q:Selector,k:Selector,parts:u8)
    requires matches!(q,Selector::Member(..)|Selector::Own(..)),relevant(q,k),parts&mask(k)==mask(k),
    ensures parts&mask(q)!=0,
{if mask(k)==9 {assert(parts&1u8!=0u8) by(bit_vector) requires parts&9u8==9u8;}}

pub(super) open spec fn symbol_query(q:Selector)->bool {
    matches!(q,Selector::Member(_,Property::AnySymbol | Property::Symbol(_))|Selector::Own(_,Property::AnySymbol | Property::Symbol(_))|Selector::Has(Property::AnySymbol | Property::Symbol(_)))
}

spec fn relevant(q:Selector,k:Selector)->bool {
    use Property::*;
    crate::property::touches(q,k,|x:Property,y:Property|match (x,y) {
        (Field(a),Field(b)) => a==b,
        (AnySymbol|Symbol(_),Field(_))|(Field(_),AnySymbol|Symbol(_)) => false,
        _=>true,
    })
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
        let v=self.table.records();
        previous(v,self.target,self.head);
        assert forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==self.target
            implies !relevant(q,v[i].address.1) by {
            if relevant(q,v[i].address.1) {
                matching_part(q,v[i].address.1,v[count(self.head)-1].parts);
            }
        }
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
        requires self.well_formed(),!symbol_query(query),self.head==Some(id),found(self.table.records(),self.target,key,data),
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
                &&& named(key) && relevant(query,key)
                &&& forall|k:Selector| #[trigger] relevant(query,k) && !indirect(k) ==> key==k || k is Absent
            } else {
                &&& c.rest.is_none()
                &&& key==query && !(query is Member)
                &&& forall|k:Selector| #[trigger] relevant(query,k) ==> key==k
            },
        ensures c.ready(self.table.records()),self.complete(query,c),
            self.indexed_scan(query,c),
    {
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
    }

    pub(super) closed spec fn complete(&self,q:Selector,c:Cursor)->bool {
        let v=self.table.records();
        forall|i:int|0<=i<v.len() ==> {
            let p=#[trigger] v[i];
            &&& c.has(v,i) ==> p.address.0==self.target
            &&& p.address.0==self.target && (relevant(q,p.address.1)
                || (q is Member && c.limit()>0 && (!c.sparse || !(named(q) || symbol_query(q)) || indirect(p.address.1)))) ==> c.has(v,i)
        }
    }

    pub(super) closed spec fn typed<T:RecordModel>(&self,t:&T,values:Seq<Value>)->bool {
        let v=self.table.records();
        forall|i:int| 0<=i<v.len() ==> {
            let slot=#[trigger] v[i].slot.0;
            slot<values.len() && t.valid(values[slot as int].ty)
        }
    }

    spec fn candidate_keys(&self,q:Selector,k:Selector,v:Seq<(Target,Selector)>)->bool {
        let exact=(self.target,k);
        let none=Seq::empty();
        v==none || v==none.push(exact) || match q {
            Selector::Member(Part::Data,n)=>{
                let removed=(self.target,Selector::Absent(n));
                k==q && (v==none.push(removed) || v==none.push(exact).push(removed))
            }
            _=>false,
        }
    }

    spec fn permitted(&self,q:Selector,p:Projection)->bool {
        let k=p.address.1;
        &&& p.address.0==self.target
        &&& named(q) || matches!(q,Selector::Own(_,Property::Field(_))) || symbol_query(q)
            ==> indirect(k) || relevant(q,k)
    }

    spec fn indexed_scan(&self,q:Selector,c:Cursor)->bool {
        let v=self.table.records();
        &&& c.pending(v).subset_of(self.candidates_for(q))
        &&& if let Selector::Member(Part::Data,k)=q {
            self.misses_name(k) ==> c.limit()==0 || c.sparse && c.exact.is_none()
        }else{true}
    }

    spec fn candidates_for(&self,q:Selector)->Set<int> {
        let v=self.table.records();
        Set::range(0,v.len() as int).filter(|i:int|self.permitted(q,v[i]))
    }

    pub(super) closed spec fn bound(&self,q:Selector)->nat {
        self.head.is_some() as nat + self.candidates_for(q).len()
    }

    pub(super) closed spec fn misses_name(&self,k:Property)->bool {
        k is Field && !self.present(Selector::Member(Part::Data,k)) && !self.present(Selector::Absent(k))
    }

    spec fn checked_guards(&self,k:Property,v:Seq<(Target,Selector)>)->bool {
        let t=self.target;
        &&& crate::coverage::costed() && self.misses_name(k) ==> v.len()==0
        &&& v.is_prefix_of(seq![(t,Selector::Prototype),(t,Selector::Integrity),
            (t,Selector::Member(Part::Getter,k)),(t,Selector::Member(Part::Setter,k))])
    }

    pub(super) closed spec fn scanned(&self,q:Selector,c:Cursor,n:nat)->bool {
        crate::coverage::costed() ==> n+c.pending(self.table.records()).len()<=self.bound(q)
    }
}
broadcast use {vstd::set_lib::range_set_properties,crate::coverage::cardinality};

spec fn reading_slot<L:Readers,C>(s:Subscriptions<L,C>,f:Fact,reader:InstanceId)->bool {
    s.dependency(f).readers.to_set().contains(current(s.site(),reader))
}

impl<S:Rows> Selection<'_,S,false> {
    pub(super) closed spec fn gathered<T:RecordModel,L:Readers,C>(&self,initial:&T,
        a:Subscriptions<L,C>,b:Subscriptions<L,C>,limit:nat,t:&T,layout:Ty)->bool {
        &&& a.retains(b) && a.memo()==b.memo()
        &&& forall|f:Fact| #[trigger] b.dependency(f).projected==a.dependency(f).projected
        &&& reading_slot(b,self.column.target.source(),self.reader)
        &&& forall|i:int| limit<=i && #[trigger] self.selects(initial,i) ==> {
            let slot=self.rows()[i].slot;
            &&& reading_slot(b,Fact::Storage(slot),self.reader)
            &&& included(t,self.values@[slot.0 as int].ty,layout)
        }
    }

    proof fn advance<T:Storage+Names,L:Readers,C>(&self,initial:&T,a:Subscriptions<L,C>,
        c:Cursor,t:&T,x:Subscriptions<L,C>,layout:Ty,d:Cursor,z:&T,y:Subscriptions<L,C>,out:Ty,pair:(Selector,Value))
        requires self.column.typed(t,self.values@),t.valid(layout),self.gathered(initial,a,x,c.limit(),t,layout),
            self.emitted(t,c,d,x,y,Some(pair)),extends(initial,t),extends(t,z),included(z,layout,out),
            included(z,pair.1.ty,out),
        ensures self.gathered(initial,a,y,d.limit(),z,out),
            forall|i:int| #[trigger] self.selects(initial,i)==self.selects(z,i),
    {
        assert forall|i:int| #![trigger self.selects(initial,i)] #![trigger self.selects(z,i)]
            self.selects(initial,i)==self.selects(t,i) && self.selects(t,i)==self.selects(z,i) by {}
        let i=choose|i:int| self.yields(t,c,d,x,y,pair,i);
        assert forall|f:Fact| reading_slot(x,f,self.reader) implies #[trigger] reading_slot(y,f,self.reader) by {
            if f!=Fact::Storage(self.rows()[i].slot) {assert(y.dependency(f)==x.dependency(f));}
        }
    }
}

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
    spec fn guarded(&self,k:Property)->bool {
        self.present(Selector::Prototype) || self.present(Selector::Integrity)
            || self.present(Selector::Member(Part::Getter,k)) || self.present(Selector::Member(Part::Setter,k))
    }

    proof fn eligible_slot<T:Names>(&self,t:&T,k:Property,c:Cursor,blocked:bool)
        requires self.well_formed(),c.ready(self.table.records()),self.complete(Selector::Member(Part::Data,k),c),
            c.limit()==0 || c.sparse && self.guarded(k) ==> blocked,
            blocked ==> c.limit()==0 || c.sparse && (self.guarded(k) || k is Field && c.exact.is_none()),
        ensures if blocked {unique_data(t,self.table.records(),self.target,k)==None}
            else {self.examined(t,k,c,None)},
    {
        let v=self.table.records();
        if c.limit()==0 || c.sparse && k is Field && c.exact.is_none() {
            assert forall|i:int| !field(v,self.target,k,i) by {
                if field(v,self.target,k,i){assert(v[i].address.0==self.target);assert(c.has(v,i));}
            }
        }else if !blocked{
            assert forall|i:int|0<=i<v.len() && #[trigger] v[i].address.0==self.target && !c.has(v,i)
                implies !conflict(t,v[i].address.1,k) && !field(v,self.target,k,i) by {}
        }
    }

    spec fn present(&self,k:Selector)->bool {
        let v=self.table.records();
        exists|i:int|0<=i<v.len() && v[i].address==(self.target,k)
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
            ==> !conflict(t,v[i].address.1,k)
        &&& forall|i:int|#[trigger] field(v,self.target,k,i) && !c.has(v,i) ==> slot==Some(v[i].slot)
        &&& slot.is_some() ==> exists|i:int|field(v,self.target,k,i) && slot==Some(v[i].slot)
    }
}

pub(super) closed spec fn property_of(k:Selector)->Option<Property>{
    match k {
        Selector::Member(_,p)|Selector::Own(_,p)|Selector::Enumerated(_,p)=>Some(p),
        _=>None,
    }
}

pub(super) closed spec fn erased(k:Selector)->bool {
    matches!(property_of(k),Some(Property::Any|Property::Index|Property::AnySymbol|Property::Argument(_)))
}

pub(super) closed spec fn obscured(k:Selector,v:Value)->Value{
    if erased(k) {Value{ty:v.ty,origin:Provenance::Open(crate::Members::Empty)}} else {v}
}

impl<S:Rows,const PROJECT:bool> Selection<'_,S,PROJECT> {
    spec fn rows(&self)->Seq<Projection>{self.column.table.records()}

    pub(super) closed spec fn valid(&self)->bool {
        self.column.well_formed() && forall|i:int|0<=i<self.rows().len() ==> #[trigger] self.rows()[i].slot.0<self.values@.len()
    }

    pub(super) closed spec fn selects<T:crate::property::NameModel>(&self,types:&T,i:int)->bool{
        let p=self.rows()[i];
        &&& 0<=i<self.rows().len() && p.address.0==self.column.target
        &&& matches_slot(types,self.key,p.address.1)
    }

    pub(super) closed spec fn witnessed<T:Names>(&self,types:&T,l:nat,a:Option<CallProbe>)->bool {
        &&& a.is_some()==(exists|i:int| l<=i && self.selects(types,i))
        &&& (a==Some(CallProbe::Known))==(exists|i:int| l<=i && self.selects(types,i)
            && (!(self.column.target is Residual) || !erased(self.rows()[i].address.1)))
    }

    spec fn answer(&self,i:int)->(Selector,Value) {
        let p=self.rows()[i];
        let value=self.values@[p.slot.0 as int];
        let request=if self.key is Enumerated {p.address.1}else{self.key};
        (p.address.1,if self.column.target is Named {value}else{obscured(request,value)})
    }

    pub(super) closed spec fn remaining(&self,c:Cursor)->bool {
        let v=self.rows();
        &&& c.ready(v)
        &&& forall|i:int| #[trigger] c.has(v,i) ==> v[i].address.0==self.column.target
        &&& forall|i:int| 0<=i<c.limit() && #[trigger] v[i].address.0==self.column.target
            && relevant(self.key,v[i].address.1) ==> c.has(v,i)
    }

    #[verifier::inline]
    spec fn first<T:Names>(&self,types:&T,a:Cursor,b:Cursor,i:int)->bool {
        &&& b.limit()<=i<a.limit() && self.selects(types,i)
        &&& forall|j:int|b.limit()<=j<a.limit() && #[trigger] self.selects(types,j) ==> j==i
    }

    pub(super) closed spec fn located<T:Names>(&self,types:&T,a:Cursor,b:Cursor,out:Option<Projection>)->bool {
        if let Some(row)=out {
            exists|i:int| self.first(types,a,b,i) && row==self.rows()[i]
        }else{
            &&& b.limit()==0
            &&& forall|i:int|i<a.limit() ==> !self.selects(types,i)
        }
    }

    #[verifier::inline]
    spec fn yields<T:Names,L:Readers,C>(&self,types:&T,a:Cursor,b:Cursor,
        x:Subscriptions<L,C>,y:Subscriptions<L,C>,pair:(Selector,Value),i:int)->bool {
        &&& self.first(types,a,b,i) && pair==self.answer(i)
        &&& added(x,y,Fact::Storage(self.rows()[i].slot),self.reader,PROJECT)
    }

    pub(super) closed spec fn emitted<T:Names,L:Readers,C>(&self,types:&T,a:Cursor,b:Cursor,
        x:Subscriptions<L,C>,y:Subscriptions<L,C>,out:Option<(Selector,Value)>)->bool {
        if let Some(pair)=out {
            exists|i:int| self.yields(types,a,b,x,y,pair,i)
        }else{
            &&& b.limit()==0 && x==y
            &&& forall|i:int|i<a.limit() ==> !self.selects(types,i)
        }
    }
}

pub(super) closed spec fn column(v:Seq<Projection>,t:Target)->Set<int> {
    Set::range(0,v.len() as int).filter(|i:int|v[i].address.0==t)
}

impl Cursor {
    pub(super) closed spec fn entry_at(self,after:Cursor,v:Seq<Projection>,out:Option<(Selector,LocId)>)->bool {
        let p=v[self.limit()-1];
        &&& out.is_some()==(self.limit()>0)
        &&& out.is_none() ==> self==after
        &&& out.is_some() ==> stepped(self,after,v,p) && out==Some((p.address.1,p.slot))
    }

    pub(super) open spec fn follows(self,v:Seq<Projection>,t:Target)->bool {
        &&& self.ready(v)
        &&& self.limit()==0 ==> self.pending(v) =~= Set::empty()
        &&& forall|i:int|#[trigger] self.has(v,i) <==> (0<=i<self.limit() && v[i].address.0==t)
    }

    pub(super) proof fn advance(self,b:Cursor,v:Seq<Projection>,t:Target,p:Projection)
        requires self.follows(v,t),b.ready(v),stepped(self,b,v,p),
        ensures b.follows(v,t),p==v[self.limit()-1],p.address.0==t,
            0<self.limit()<=v.len(),b.limit()<self.limit(),
            b.pending(v).len()+1==self.pending(v).len(),
            forall|i:int|b.limit()<=i<self.limit()-1 ==> #[trigger] v[i].address.0!=t,
    {
        assert forall|i:int|b.limit()<=i<self.limit()-1 implies #[trigger] v[i].address.0!=t by {
            assert(!self.has(v,i));
        }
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
            &&& c.pending(v)==column(v,self.target)
        })
    {
        let v=self.table.records();
        assert(c.pending(v) =~= column(v,self.target));
    }
}
}
